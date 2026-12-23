module

public import NLW.Acoustic.ShiftedNormalRegularity
import all NLW.Acoustic.ShiftedNormalRegularity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space

/-! # Weak derivative words of a limit of smooth regularized solves

Section 5.6 (removal of the smoothing) and Section 6.5, Theorem 3(i). The regularized solves are
smooth, and their commuted estimates bound the derivative words of each order uniformly in the
smoothing parameter. The selected inverse is a limit of these solves against test functions only.
Here the uniform bounds are passed to the weak derivative words of the limit, after multiplication
by a cutoff: a tempered distribution bounded by the `L²` norm of the test is an `L²` function, and
the pairings of the words converge. No regularity of the limit is assumed.
-/

public section

open Filter Function MeasureTheory Set TemperedDistribution LineDeriv
open scoped ContDiff ENNReal InnerProductSpace Topology SchwartzMap LineDeriv

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {κ : Type*}

/-- A tempered distribution bounded by the `L²` norm of the test function is
represented by a square integrable function. -/
theorem memSobolev_zero_of_norm_apply_le (T : 𝓢'(E, ℂ)) {M : ℝ}
    (h : ∀ φ : 𝓢(E, ℂ), ‖T φ‖ ≤ M * ‖φ.toLp 2 (volume : Measure E)‖) :
    MemSobolev 0 2 T := by
  let e := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)
  have hd : DenseRange e.toLinearMap :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  let l : Lp ℂ 2 (volume : Measure E) →L[ℂ] ℂ :=
    LinearMap.extendOfNorm T.toLinearMap e.toLinearMap
  have hl (φ : 𝓢(E, ℂ)) : l (φ.toLp 2 volume) = T φ :=
    LinearMap.extendOfNorm_eq (f := T.toLinearMap) (e := e.toLinearMap) hd ⟨M, h⟩ φ
  let g : Lp ℂ 2 (volume : Measure E) := (InnerProductSpace.toDual ℂ _).symm l
  refine memSobolev_zero_iff.mpr ⟨star g, ?_⟩
  ext φ
  rw [Lp.toTemperedDistribution_apply, ← hl φ,
    ← InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (y := l), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp two_ne_zero volume, Lp.coeFn_star g] with x hx hg
  rw [hx, hg]
  simp only [RCLike.inner_apply, Pi.star_apply, smul_eq_mul, RCLike.star_def]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Convergence against Schwartz tests passes to every derivative word. -/
theorem tendsto_shiftedWeakWord_apply {ι : Type*} {l : Filter ι} (d : Option κ → E)
    {T : ι → 𝓢'(E, ℂ)} {T₀ : 𝓢'(E, ℂ)}
    (h : ∀ φ, Tendsto (fun j ↦ T j φ) l (𝓝 (T₀ φ))) (w : List (Option κ)) :
    ∀ φ, Tendsto (fun j ↦ shiftedWeakWord d w (T j) φ) l (𝓝 (shiftedWeakWord d w T₀ φ)) := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    intro φ
    exact ih (-∂_{d i} φ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coefficientWord_append (d : Option κ → E) (p q : List (Option κ)) (a : E → ℂ) :
    shiftedCoefficientWord d (p ++ q) a =
      shiftedCoefficientWord d p (shiftedCoefficientWord d q a) := by
  induction p with
  | nil => rfl
  | cons j p ih => simp only [List.cons_append, shiftedCoefficientWord, ih]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_coefficientWord (d : Option κ → E) (w : List (Option κ)) {a : E → ℂ}
    {n : ℕ} (ha : ContDiff ℝ (n + w.length : ℕ) a) :
    ContDiff ℝ n (shiftedCoefficientWord d w a) := by
  induction w generalizing n with
  | nil => exact ha
  | cons i w ih =>
    have h : ContDiff ℝ (n + 1 : ℕ) (shiftedCoefficientWord d w a) := by
      apply ih
      convert ha using 2
      simp only [List.length_cons]
      omega
    exact (h.fderiv_right (m := n) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasCompactSupport_coefficientWord (d : Option κ → E) (w : List (Option κ))
    {a : E → ℂ} (ha : HasCompactSupport a) :
    HasCompactSupport (shiftedCoefficientWord d w a) := by
  induction w with
  | nil => exact ha
  | cons i w ih => exact ih.fderiv_apply (𝕜 := ℝ) (d i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coefficientWord_add (d : Option κ → E) (w : List (Option κ)) {a b : E → ℂ}
    (ha : ContDiff ℝ w.length a) (hb : ContDiff ℝ w.length b) :
    shiftedCoefficientWord d w (a + b) =
      shiftedCoefficientWord d w a + shiftedCoefficientWord d w b := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hle : ((w.length : ℕ) : ℕ∞ω) ≤ ((i :: w).length : ℕ) := by
      exact_mod_cast Nat.le_succ _
    have hda := (contDiff_coefficientWord (n := 1) d w
      (by simpa only [List.length_cons, add_comm] using ha)).differentiable (by simp)
    have hdb := (contDiff_coefficientWord (n := 1) d w
      (by simpa only [List.length_cons, add_comm] using hb)).differentiable (by simp)
    funext x
    simp only [shiftedCoefficientWord, ih (ha.of_le hle) (hb.of_le hle)]
    rw [fderiv_add (hda x) (hdb x)]
    rfl

private theorem integrable_schwartz_mul (φ : 𝓢(E, ℂ)) {f : E → ℂ} (hf : Continuous f)
    (hs : HasCompactSupport f) : Integrable (fun x ↦ φ x * f x) (volume : Measure E) :=
  (φ.continuous.mul hf).integrable_of_hasCompactSupport hs.mul_left

/-- The weak words of a compactly supported function with enough classical
derivatives are its classical derivative words. -/
theorem shiftedWeakWord_toLp_apply (d : Option κ → E) {f : E → ℂ}
    (hs : HasCompactSupport f) (hm : MemLp f 2 (volume : Measure E)) (w : List (Option κ))
    (hf : ContDiff ℝ w.length f) (φ : 𝓢(E, ℂ)) :
    shiftedWeakWord d w ((hm.toLp f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) φ =
      ∫ x, φ x * shiftedCoefficientWord d w f x := by
  induction w generalizing φ with
  | nil =>
    change ((hm.toLp f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) φ = ∫ x, φ x * f x
    rw [Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul]
  | cons i w ih =>
    have hw : ContDiff ℝ (1 : ℕ) (shiftedCoefficientWord d w f) :=
      contDiff_coefficientWord d w (by simpa only [List.length_cons, add_comm] using hf)
    have hw' : Continuous (shiftedCoefficientWord d (i :: w) f) :=
      (contDiff_coefficientWord (n := 0) d (i :: w) (by simpa only [zero_add] using hf)).continuous
    have hc := hasCompactSupport_coefficientWord d w hs
    change shiftedWeakWord d w ((hm.toLp f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))
      (-∂_{d i} φ) = _
    rw [ih (hf.of_le (by exact_mod_cast Nat.le_succ _))]
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure E)) (f := fun x ↦ φ x) (g := shiftedCoefficientWord d w f)
      (v := d i) (integrable_schwartz_mul (∂_{d i} φ) hw.continuous hc)
      (integrable_schwartz_mul φ hw' (hasCompactSupport_coefficientWord d (i :: w) hs))
      (integrable_schwartz_mul φ hw.continuous hc) (fun x _ ↦ φ.differentiableAt)
      (fun x _ ↦ hw.differentiable (by simp) x)
    refine Eq.trans ?_ hibp.symm
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    simp only [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, neg_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A smooth cutoff supported in an open set where `h` is `C^n` gives a global
`C^n` product. -/
theorem contDiff_mul_of_tsupport_subset {n : ℕ} {χ h : E → ℂ} {V : Set E} (hV : IsOpen V)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V) (hh : ContDiffOn ℝ n h V) :
    ContDiff ℝ n (fun x ↦ χ x * h x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ V
  · exact (hχ.of_le (by exact_mod_cast le_top)).contDiffAt.mul (hh.contDiffAt (hV.mem_nhds hx))
  · have hz : (fun x ↦ χ x * h x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hs h))] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hz

/-- Leibniz bound for one cutoff and a family with uniformly bounded derivative words on a compact
set (Section 5.5). -/
theorem exists_eLpNorm_coefficientWord_mul_le {ι : Type*} {l : Filter ι} (d : Option κ → E)
    {V K : Set E} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) (w : List (Option κ)) :
    ∀ (χ : E → ℂ) (h : ι → E → ℂ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
      (∀ j, ContDiffOn ℝ w.length (h j) V) →
      (∀ p : List (Option κ), p.length ≤ w.length → ∃ M : NNReal, ∀ᶠ j in l,
        eLpNorm (shiftedCoefficientWord d p (h j)) 2 (volume.restrict K) ≤ M) →
      ∃ M : NNReal, ∀ᶠ j in l,
        eLpNorm (shiftedCoefficientWord d w fun x ↦ χ x * h j x) 2 (volume : Measure E) ≤ M := by
  induction w using List.reverseRecOn with
  | nil =>
    intro χ h hχ hs hh hb
    obtain ⟨M, hM⟩ := hb [] le_rfl
    have hcs : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport χ) hs
    obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hcs
    refine ⟨C.toNNReal * M, hM.mono fun j hj ↦ ?_⟩
    have hsupp : support (fun x ↦ χ x * h j x) ⊆ K := fun x hx ↦
      hs (subset_tsupport χ (left_ne_zero_of_mul hx))
    have hc₀ : Continuous (fun x ↦ χ x * h j x) :=
      (contDiff_mul_of_tsupport_subset (n := 0) hV hχ (hs.trans hKV) (hh j)).continuous
    change eLpNorm (fun x ↦ χ x * h j x) 2 volume ≤ _
    rw [← eLpNorm_restrict_eq_of_support_subset hc₀.aestronglyMeasurable hsupp]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := C.toNNReal) (g := h j)
      hc₀.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_) 2).trans ?_
    · have hx : ‖χ x‖₊ ≤ C.toNNReal :=
        NNReal.coe_le_coe.mp ((hC x).trans (Real.le_coe_toNNReal C))
      rw [nnNorm_mul]
      gcongr
    · rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul]
      exact mul_le_mul_right hj _
  | append_singleton w i ih =>
    intro χ h hχ hs hh hb
    have hlen : (w ++ [i]).length = w.length + 1 := by simp
    let χ' : E → ℂ := fun x ↦ fderiv ℝ χ x (d i)
    let h' : ι → E → ℂ := fun j x ↦ fderiv ℝ (h j) x (d i)
    have hχ' : ContDiff ℝ ∞ χ' := (hχ.fderiv_right (by simp)).clm_apply contDiff_const
    have hs' : tsupport χ' ⊆ K := (tsupport_fderiv_apply_subset ℝ (d i)).trans hs
    have hh₀ (j : ι) : ContDiffOn ℝ w.length (h j) V :=
      (hh j).of_le (by rw [hlen]; exact_mod_cast Nat.le_succ _)
    have hh' (j : ι) : ContDiffOn ℝ w.length (h' j) V :=
      ((hh j).fderiv_of_isOpen hV (by rw [hlen]; exact_mod_cast le_rfl)).clm_apply contDiffOn_const
    obtain ⟨M₁, h₁⟩ := ih χ' h hχ' hs' hh₀ fun p hp ↦ hb p (by omega)
    obtain ⟨M₂, h₂⟩ := ih χ h' hχ hs hh' fun p hp ↦ by
      obtain ⟨M, hM⟩ := hb (p ++ [i]) (by simp; omega)
      refine ⟨M, hM.mono fun j hj ↦ ?_⟩
      rwa [coefficientWord_append] at hj
    refine ⟨M₁ + M₂, ?_⟩
    filter_upwards [h₁, h₂] with j hj₁ hj₂
    have hc₁ := contDiff_mul_of_tsupport_subset hV hχ' (hs'.trans hKV) (hh₀ j)
    have hc₂ := contDiff_mul_of_tsupport_subset hV hχ (hs.trans hKV) (hh' j)
    have he : shiftedCoefficientWord d [i] (fun x ↦ χ x * h j x) =
        (fun x ↦ χ' x * h j x) + fun x ↦ χ x * h' j x := by
      funext x
      change fderiv ℝ (fun x ↦ χ x * h j x) x (d i) = χ' x * h j x + χ x * h' j x
      by_cases hx : x ∈ V
      · have hd : DifferentiableAt ℝ (h j) x :=
          ((hh j).contDiffAt (hV.mem_nhds hx)).differentiableAt (by rw [hlen]; simp)
        rw [fderiv_fun_mul (hχ.differentiable (by simp) x) hd]
        simp only [add_apply, smul_apply, smul_eq_mul, χ', h']
        ring
      · have hx' : x ∉ tsupport χ := fun hn ↦ hx (hKV (hs hn))
        have hz := notMem_tsupport_iff_eventuallyEq.mp hx'
        have hz' : (fun x ↦ χ x * h j x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [hz] with y hy
          rw [hy, Pi.zero_apply, zero_mul]
        have h₀ : χ x = 0 := hz.eq_of_nhds
        have h₀' : χ' x = 0 := by
          change fderiv ℝ χ x (d i) = 0
          rw [fderiv_of_notMem_tsupport ℝ hx']
          rfl
        rw [hz'.fderiv_eq, h₀, h₀', fderiv_const_apply]
        simp
    rw [coefficientWord_append, he, coefficientWord_add d w hc₁ hc₂, ENNReal.coe_add]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hj₁ hj₂)

/-- **Removal of smoothing for derivative words** (Section 5.6 and Theorem 3(i)). Let `h j` be `C^N`
on the open set `V`, with derivative words up to order `N` bounded in `L²` of each compact subset
uniformly in `j`, and converging to `u` against smooth tests supported in `V`. Then near each point
of `V` the limit agrees with an `L²` function all of whose weak derivative words up to order `N` are
square integrable. -/
theorem exists_localWords_of_testLimit {ι : Type*} {l : Filter ι} [l.NeBot]
    (d : Option κ → E) {V : Set E} (hV : IsOpen V) {N : ℕ} (h : ι → E → ℂ) (u : E → ℂ)
    (hu : ∀ K ⊆ V, IsCompact K → MemLp u 2 (volume.restrict K))
    (hh : ∀ j, ContDiffOn ℝ N (h j) V)
    (hb : ∀ K ⊆ V, IsCompact K → ∀ p : List (Option κ), p.length ≤ N →
      ∃ M : NNReal, ∀ᶠ j in l,
        eLpNorm (shiftedCoefficientWord d p (h j)) 2 (volume.restrict K) ≤ M)
    (hlim : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      Tendsto (fun j ↦ ∫ x, φ x * h j x) l (𝓝 (∫ x, φ x * u x)))
    {x : E} (hx : x ∈ V) :
    ∃ (V' : Set E) (v : Lp ℂ 2 (volume : Measure E)), IsOpen V' ∧ x ∈ V' ∧ V' ⊆ V ∧
      v =ᵐ[volume.restrict V'] u ∧
      ∀ w : List (Option κ), w.length ≤ N →
        MemSobolev 0 2 (shiftedWeakWord d w (v : 𝓢'(E, ℂ))) := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV x hx
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let χ : E → ℂ := fun y ↦ (b y : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hsb : tsupport χ ⊆ Metric.closedBall x (r / 2) := by
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    have hy' : y ∈ support b := fun h0 ↦ hy (by change (b y : ℂ) = 0; rw [h0]; simp)
    exact Metric.ball_subset_closedBall (b.support_eq ▸ hy')
  have hK : IsCompact (Metric.closedBall x (r / 2)) := isCompact_closedBall _ _
  have hKV : Metric.closedBall x (r / 2) ⊆ V :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrV
  have hcs : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport χ) hsb
  obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hcs
  have hmu : MemLp (fun y ↦ χ y * u y) 2 (volume : Measure E) := by
    have h₁ : MemLp (fun y ↦ χ y * u y) 2 (volume.restrict (Metric.closedBall x (r / 2))) :=
      ((hu _ hKV hK).norm.const_mul C).mono'
        (hχ.continuous.aestronglyMeasurable.mul (hu _ hKV hK).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))
    have hKm : NullMeasurableSet (Metric.closedBall x (r / 2)) (volume : Measure E) :=
      hK.isClosed.measurableSet.nullMeasurableSet
    have h₂ := (memLp_indicator_iff_restrict hKm).mpr h₁
    have he : (Metric.closedBall x (r / 2)).indicator (fun y ↦ χ y * u y) =
        fun y ↦ χ y * u y := by
      rw [indicator_eq_self]
      exact fun y hy ↦ hsb (subset_tsupport χ (left_ne_zero_of_mul hy))
    rwa [he] at h₂
  have hcd (j : ι) : ContDiff ℝ N (fun y ↦ χ y * h j y) :=
    contDiff_mul_of_tsupport_subset hV hχ (hsb.trans hKV) (hh j)
  have hcj (j : ι) : HasCompactSupport (fun y ↦ χ y * h j y) := hcs.mul_right
  have hmj (j : ι) : MemLp (fun y ↦ χ y * h j y) 2 (volume : Measure E) :=
    (hcd j).continuous.memLp_of_hasCompactSupport (hcj j)
  refine ⟨Metric.ball x (r / 4), hmu.toLp _, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), (Metric.ball_subset_ball (by linarith)).trans hrV,
    ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hmu.coeFn_toLp,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hyb
    have h1 : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hyb)
    rw [hy]
    change (b y : ℂ) * u y = u y
    rw [h1, Complex.ofReal_one, one_mul]
  · intro w hw
    have hlim' (φ : 𝓢(E, ℂ)) : Tendsto
        (fun j ↦ (((hmj j).toLp _ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) φ) l
        (𝓝 (((hmu.toLp _ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) φ)) := by
      have hpair (g : E → ℂ) (hg : MemLp (fun y ↦ χ y * g y) 2 (volume : Measure E)) :
          ((hg.toLp _ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) φ =
            ∫ y, (φ y * χ y) * g y := by
        rw [Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with y hy
        rw [hy, smul_eq_mul, mul_assoc]
      simp only [hpair]
      exact hlim _ ((φ.smooth ⊤).mul hχ) hcs.mul_left
        ((tsupport_mul_subset_right).trans (hsb.trans hKV))
    obtain ⟨M, hM⟩ := exists_eLpNorm_coefficientWord_mul_le (l := l) d hV hK hKV w χ h hχ hsb
      (fun j ↦ (hh j).of_le (by exact_mod_cast hw))
      (fun p hp ↦ hb _ hKV hK p (hp.trans hw))
    apply memSobolev_zero_of_norm_apply_le (M := M)
    intro φ
    refine le_of_tendsto (tendsto_shiftedWeakWord_apply d hlim' w φ).norm ?_
    filter_upwards [hM] with j hj
    have hwd : ContDiff ℝ w.length (fun y ↦ χ y * h j y) :=
      (hcd j).of_le (by exact_mod_cast hw)
    have hD : Continuous (shiftedCoefficientWord d w fun y ↦ χ y * h j y) :=
      (contDiff_coefficientWord (n := 0) d w (by simpa only [zero_add] using hwd)).continuous
    rw [shiftedWeakWord_toLp_apply d (hcj j) (hmj j) w hwd φ]
    have hH : eLpNorm ((φ : E → ℂ) • shiftedCoefficientWord d w fun y ↦ χ y * h j y) 1
        (volume : Measure E) ≤ eLpNorm φ 2 volume * M :=
      (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
        φ.continuous.aestronglyMeasurable hD.aestronglyMeasurable).trans (mul_le_mul_right hj _)
    have hφ : eLpNorm φ 2 (volume : Measure E) ≠ (⊤ : ℝ≥0∞) :=
      (φ.memLp 2 two_ne_zero volume).eLpNorm_ne_top
    have hi : ‖∫ y, φ y * shiftedCoefficientWord d w (fun y ↦ χ y * h j y) y‖ₑ ≤
        eLpNorm φ 2 volume * M := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [eLpNorm_one_eq_lintegral_eNorm (φ.continuous.smul hD).aestronglyMeasurable] at hH
      exact hH
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hφ ENNReal.coe_ne_top) hi
    rw [toReal_eNorm,ENNReal.toReal_mul, ENNReal.coe_toReal, mul_comm] at ht
    rwa [SchwartzMap.norm_toLp]

end NLW
