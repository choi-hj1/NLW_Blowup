module

public import NLW.Radial.JoinedLinearBaseClosure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Averages in one direction with powers of a peaked kernel

Proposition 5.3, step 1 of the proof (density of the sources). For a nonnegative kernel `c` on
`[-1/2, 1/2]` with the unique maximum `c 0 = 1`, the averages of a smooth function in a direction
`e` with the density `c ^ n / ∫ c ^ n` approximate the function: for each compact set, order and
error there is an exponent `n` whose average is within the error with all derivatives up to that
order. The kernel is assumed smooth.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

local notation "I₀" => Icc (-(1 / 2) : ℝ) (1 / 2)

/-- A kernel on `[-1/2, 1/2]` with values in `[0, 1]` and the value one only at zero. -/
structure IsJoinedLinearBasePeak (c : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ c
  zero : c 0 = 1
  nonneg : ∀ t ∈ I₀, 0 ≤ c t
  lt_one : ∀ t ∈ I₀, t ≠ 0 → c t < 1

/-- The average in the direction `e` with the density `c ^ n / ∫ c ^ n`. -/
@[expose] noncomputable def joinedLinearBaseAverage (c : ℝ → ℝ) (n : ℕ) (e : E) (f : E → F) (z : E)
    : F :=
  (∫ t in I₀, c t ^ n)⁻¹ • ∫ t in I₀, c t ^ n • f (z - t • e)

section Smooth

variable {c : ℝ → ℝ} {n : ℕ} {e : E} {f : E → F}

private theorem contDiff_integrand (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (uncurry fun (z : E) (t : ℝ) => c t ^ n • f (z - t • e)) :=
  ((hc.comp contDiff_snd).pow n).smul (hf.comp (contDiff_fst.sub (contDiff_snd.smul
      contDiff_const)))

theorem contDiff_joinedLinearBaseAverage (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (joinedLinearBaseAverage c n e f) :=
  contDiff_const.smul ((contDiff_integrand hc hf).parametric_integral isCompact_Icc Subset.rfl
    measure_Icc_lt_top.ne)

private theorem fderiv_average (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (joinedLinearBaseAverage c n e f) = joinedLinearBaseAverage c n e (fderiv ℝ f) := by
  funext z
  have hF := contDiff_integrand (n := n) (e := e) hc hf
  have hd (z : E) (t : ℝ) : HasFDerivAt (fun z => c t ^ n • f (z - t • e))
      (c t ^ n • fderiv ℝ f (z - t • e)) z := by
    have h := ((hf.differentiable (by simp)) (z - t • e)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const (t • e))
    exact h.const_smul (c t ^ n)
  have hd' : (fun p : E × ℝ => fderiv ℝ (fun z => c p.2 ^ n • f (z - p.2 • e)) p.1) =
      uncurry fun (z : E) (t : ℝ) => c t ^ n • fderiv ℝ f (z - t • e) :=
    funext fun p => (hd p.1 p.2).fderiv
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := (volume : Measure ℝ))
    (F := fun (z : E) (t : ℝ) => c t ^ n • f (z - t • e)) (x₀ := z) (u := univ) (k := I₀) (s := I₀)
    univ_mem isCompact_Icc measurableSet_Icc measure_Icc_lt_top.ne Subset.rfl
    hF.continuous.continuousOn
    (fun t _ z _ => (hd z t).differentiableAt.differentiableWithinAt)
    (by
      rw [hd']
      exact (contDiff_integrand hc (hf.fderiv_right (m := ∞) (by simp))).continuous.continuousOn)
  have h₁ := h.const_smul (∫ t in I₀, c t ^ n)⁻¹
  refine h₁.fderiv.trans ?_
  rw [joinedLinearBaseAverage]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun t => (hd z t).fderiv))

private theorem average_equiv (L : F ≃ₗᵢ[ℝ] G) (z : E) :
    joinedLinearBaseAverage c n e (fun z => L (f z)) z = L (joinedLinearBaseAverage c n e f z) := by
  rw [joinedLinearBaseAverage, joinedLinearBaseAverage, map_smul]
  congr 1
  exact (integral_congr_ae (Eventually.of_forall fun t => (map_smul L _ _).symm)).trans
    (L.toContinuousLinearEquiv.integral_comp_comm _)

/-- The derivatives of an average are the averages of the derivatives. -/
theorem iteratedFDeriv_joinedLinearBaseAverage (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    iteratedFDeriv ℝ i (joinedLinearBaseAverage c n e f) =
      joinedLinearBaseAverage c n e (iteratedFDeriv ℝ i f) := by
  induction i with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    exact funext fun z => (average_equiv (f := f)
      (continuousMultilinearCurryFin0 ℝ E F).symm z).symm
  | succ i ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih,
      fderiv_average hc (hf.iteratedFDeriv_right (m := ∞) (by simp)),
          iteratedFDeriv_succ_eq_comp_left]
    exact funext fun z =>
      (average_equiv (f := fderiv ℝ (iteratedFDeriv ℝ i f))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F).symm z).symm

end Smooth

section Converge

variable {c : ℝ → ℝ}

private theorem tendsto_peak (hc : IsJoinedLinearBasePeak c) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ => (∫ t in I₀, c t ^ n)⁻¹ • ∫ t in I₀, c t ^ n • g t) atTop (𝓝 (g 0)) := by
  refine tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    isCompact_Icc hc.smooth.continuous.continuousOn (fun t ht h => ?_) hc.nonneg ?_ ?_
        hg.continuousOn
  · rw [hc.zero]
    exact hc.lt_one t ht h
  · rw [hc.zero]
    exact one_pos
  · rw [interior_Icc, closure_Ioo (by norm_num)]
    constructor <;> norm_num

theorem IsJoinedLinearBasePeak.eventually_ne (hc : IsJoinedLinearBasePeak c) :
    ∀ᶠ n : ℕ in atTop, (∫ t in I₀, c t ^ n) ≠ 0 := by
  have h := (tendsto_peak hc (continuous_const (y := (1 : ℝ)))).eventually_ne one_ne_zero
  filter_upwards [h] with n hn h₀
  rw [h₀, inv_zero, zero_smul] at hn
  exact hn rfl

private theorem eventually_average_sub_le [CompleteSpace F] (hc : IsJoinedLinearBasePeak c) (e : E)
    {g : E → F} (hg : Continuous g) {K : Set E} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, ‖g z - joinedLinearBaseAverage c n e g z‖ ≤ δ := by
  let W : ℝ → ℝ := fun t => sSup ((fun z => ‖g z - g (z - t • e)‖) '' K)
  have hW : Continuous W := hK.continuous_sSup (f := fun (t : ℝ) (z : E) => ‖g z - g (z - t • e)‖)
    ((hg.comp continuous_snd).sub (hg.comp (continuous_snd.sub
      (continuous_fst.smul continuous_const)))).norm
  have hW₀ : W 0 = 0 := by
    change sSup ((fun z => ‖g z - g (z - (0 : ℝ) • e)‖) '' K) = 0
    simp only [zero_smul, sub_zero, sub_self, norm_zero]
    rcases K.eq_empty_or_nonempty with h | h
    · rw [h, image_empty, Real.sSup_empty]
    · rw [h.image_const, csSup_singleton]
  have h₁ := tendsto_peak hc hW
  rw [hW₀] at h₁
  filter_upwards [h₁.eventually_le_const hδ, hc.eventually_ne] with n hn hne z hz
  have hcn : Continuous fun t => c t ^ n := hc.smooth.continuous.pow n
  have hgz : Continuous fun t : ℝ => g (z - t • e) :=
    hg.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hI : 0 ≤ ∫ t in I₀, c t ^ n :=
    setIntegral_nonneg measurableSet_Icc fun t ht => pow_nonneg (hc.nonneg t ht) n
  have he : g z - joinedLinearBaseAverage c n e g z =
      (∫ t in I₀, c t ^ n)⁻¹ • ∫ t in I₀, c t ^ n • (g z - g (z - t • e)) := by
    have hi₁ : IntegrableOn (fun t => c t ^ n • g z) I₀ :=
      (hcn.smul continuous_const).continuousOn.integrableOn_Icc
    have hi₂ : IntegrableOn (fun t => c t ^ n • g (z - t • e)) I₀ :=
      (hcn.smul hgz).continuousOn.integrableOn_Icc
    simp only [smul_sub]
    rw [integral_sub hi₁ hi₂, integral_smul_const, smul_sub, inv_smul_smul₀ hne]
    rfl
  rw [he, norm_smul, norm_inv, Real.norm_of_nonneg hI]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hI)) hn
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (hcn.smul (continuous_const.sub hgz)).norm.continuousOn.integrableOn_Icc
    (hcn.smul hW).continuousOn.integrableOn_Icc measurableSet_Icc fun t ht => ?_)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hc.nonneg t ht) n)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hc.nonneg t ht) n)
  refine le_csSup ?_ (mem_image_of_mem (fun z => ‖g z - g (z - t • e)‖) hz)
  exact (hK.image (hg.sub (hg.comp (continuous_id.sub continuous_const))).norm).bddAbove

/-- On a compact set and up to a given order of derivatives, some average is within `δ` of the
function. -/
theorem IsJoinedLinearBasePeak.exists_average (hc : IsJoinedLinearBasePeak c) (e : E) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ z ∈ K, BallPointJetLe m (fun y => f y - joinedLinearBaseAverage c n e f y) z δ := by
  have h (i : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ i f z - joinedLinearBaseAverage c n e (iteratedFDeriv ℝ i f) z‖ ≤ δ :=
    eventually_average_sub_le hc e (hf.continuous_iteratedFDeriv (by simp)) hK hδ
  have h₁ : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (m + 1), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ i f z - joinedLinearBaseAverage c n e (iteratedFDeriv ℝ i f) z‖ ≤ δ :=
    (Finset.eventually_all _).2 fun i _ => h i
  obtain ⟨n, hn⟩ := h₁.exists
  refine ⟨n, fun z hz i hi => ?_⟩
  have h₂ : iteratedFDeriv ℝ i (fun y => f y - joinedLinearBaseAverage c n e f y) z =
      iteratedFDeriv ℝ i f z - iteratedFDeriv ℝ i (joinedLinearBaseAverage c n e f) z :=
    iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt
      ((contDiff_joinedLinearBaseAverage hc.smooth hf).of_le (by simp)).contDiffAt
  rw [h₂, iteratedFDeriv_joinedLinearBaseAverage hc.smooth hf]
  exact hn i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) z hz

end Converge

end NLW
