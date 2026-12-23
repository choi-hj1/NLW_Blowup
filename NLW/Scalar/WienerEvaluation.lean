module

public import NLW.Scalar.RiccatiSlab
public import NLW.Scalar.WienerConvolutionCLM
public import NLW.Scalar.WienerTail
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Bounded angle evaluation of encoded Wiener series

The exponential weight controls each fixed order of angle differentiation.
The resulting evaluation maps commute with logarithmic differentiation of a
smooth parameter branch on an open set.
-/

public section

open Filter
open scoped ContDiff lp Topology

namespace NLW

private noncomputable def wienerAngleSum (a : ℝ) (m : ℕ) (θ : ℝ)
    (x : ℓ¹(ℤ, ℂ)) : ℂ :=
  ∑' j : ℤ, (2 * (j : ℂ) * Complex.I) ^ m * wienerDecode a x j * wienerMode j θ

private theorem norm_wienerAngleSum_le {a : ℝ} (ha : 0 < a) (m : ℕ) (θ : ℝ)
    (x : ℓ¹(ℤ, ℂ)) :
    ‖wienerAngleSum a m θ x‖ ≤ ((m.factorial : ℝ) * (2 / a) ^ m) * ‖x‖ := by
  obtain ⟨hs, hbound⟩ := wiener_angle_sum_bound ha (wienerSummable_decode a x) m θ
  rw [wienerNorm_decode] at hbound
  exact (norm_tsum_le_tsum_norm hs).trans hbound

/-- Evaluation of the order-`m` angle derivative at `θ`, on encoded Wiener sequences. -/
noncomputable def wienerAngleEvalCLM (a : ℝ) (ha : 0 < a) (m : ℕ) (θ : ℝ) :
    ℓ¹(ℤ, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := wienerAngleSum a m θ
      map_add' := fun x y => by
        have hx := (wiener_angle_sum_bound ha (wienerSummable_decode a x) m θ).1.of_norm
        have hy := (wiener_angle_sum_bound ha (wienerSummable_decode a y) m θ).1.of_norm
        simp only [wienerAngleSum, wienerDecode_add, Pi.add_apply, mul_add, add_mul]
        exact hx.tsum_add hy
      map_smul' := fun c x => by
        simp only [wienerAngleSum, wienerDecode_smul, Pi.smul_apply, RingHom.id_apply,
          mul_smul_comm, smul_mul_assoc, tsum_const_smul''] }
    ((m.factorial : ℝ) * (2 / a) ^ m) (norm_wienerAngleSum_le ha m θ)

/-- The evaluation map sums the decoded coefficients multiplied by their differentiated modes. -/
theorem wienerAngleEvalCLM_apply (a : ℝ) (ha : 0 < a) (m : ℕ) (θ : ℝ)
    (x : ℓ¹(ℤ, ℂ)) :
    wienerAngleEvalCLM a ha m θ x =
      ∑' j : ℤ, (2 * (j : ℂ) * Complex.I) ^ m * wienerDecode a x j * wienerMode j θ := by
  unfold wienerAngleEvalCLM wienerAngleSum
  rfl

/-- The angle derivative evaluation maps have a uniform operator bound in the angle. -/
theorem norm_wienerAngleEvalCLM_le (a : ℝ) (ha : 0 < a) (m : ℕ) (θ : ℝ) :
    ‖wienerAngleEvalCLM a ha m θ‖ ≤ (m.factorial : ℝ) * (2 / a) ^ m :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
    rw [wienerAngleEvalCLM_apply]
    exact norm_wienerAngleSum_le ha m θ x

/-- The bounded real-linear evaluation map at angle `θ`. -/
noncomputable def wienerEvalCLM (a : ℝ) (ha : 0 < a) (θ : ℝ) : ℓ¹(ℤ, ℂ) →L[ℝ] ℂ :=
  wienerAngleEvalCLM a ha 0 θ

/-- The angle derivative evaluation is the actual iterated derivative of the decoded series. -/
theorem wienerAngleEvalCLM_eq_iteratedDeriv (a : ℝ) (ha : 0 < a) (m : ℕ) (θ : ℝ)
    (x : ℓ¹(ℤ, ℂ)) :
    wienerAngleEvalCLM a ha m θ x = iteratedDeriv m (wienerEval (wienerDecode a x)) θ := by
  rw [wienerAngleEvalCLM_apply, iteratedDeriv_wienerEval ha (wienerSummable_decode a x)]

/-- Applying the order-zero map evaluates the decoded series. -/
@[simp] theorem wienerEvalCLM_apply (a : ℝ) (ha : 0 < a) (θ : ℝ) (x : ℓ¹(ℤ, ℂ)) :
    wienerEvalCLM a ha θ x = wienerEval (wienerDecode a x) θ := by
  simpa only [wienerEvalCLM, iteratedDeriv_zero] using
    wienerAngleEvalCLM_eq_iteratedDeriv a ha 0 θ x

/-- Plain evaluation has operator norm at most one at every angle. -/
theorem norm_wienerEvalCLM_le (a : ℝ) (ha : 0 < a) (θ : ℝ) :
    ‖wienerEvalCLM a ha θ‖ ≤ 1 := by
  simpa only [wienerEvalCLM, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one] using
    norm_wienerAngleEvalCLM_le a ha 0 θ

private theorem iteratedLogDeriv_clm_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {s : Set ℝ} (hs : IsOpen s) {g : ℝ → E}
    (hg : ContDiffOn ℝ ∞ g s) (r : ℕ) {k : ℝ} (hk : k ∈ s) :
    iteratedLogDeriv r (L ∘ g) k = L (iteratedLogDeriv r g k) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    have hnear : ∀ᶠ q in 𝓝 k, q ∈ s := hs.mem_nhds hk
    have heq : iteratedLogDeriv r (L ∘ g) =ᶠ[𝓝 k] L ∘ iteratedLogDeriv r g :=
      hnear.mono fun _ hq => ih hq
    have hd : DifferentiableAt ℝ (iteratedLogDeriv r g) k :=
      ((contDiffOn_iteratedLogDeriv hs hg r k hk).contDiffAt (hs.mem_nhds hk)).differentiableAt
        (by simp)
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, heq.deriv_eq,
      (L.hasFDerivAt.comp_hasDerivAt k hd.hasDerivAt).deriv, map_smul]

/-- Logarithmic derivatives of a smooth encoded branch commute with every angle evaluation map. -/
theorem iteratedLogDeriv_wienerAngleEvalCLM (a : ℝ) (ha : 0 < a) (m r : ℕ) (θ : ℝ)
    {s : Set ℝ} (hs : IsOpen s) {g : ℝ → ℓ¹(ℤ, ℂ)}
    (hg : ContDiffOn ℝ ∞ g s) {k : ℝ} (hk : k ∈ s) :
    iteratedLogDeriv r (fun q => wienerAngleEvalCLM a ha m θ (g q)) k =
      wienerAngleEvalCLM a ha m θ (iteratedLogDeriv r g k) :=
  iteratedLogDeriv_clm_comp _ hs hg r hk

/-- Logarithmic derivatives of the evaluated series are the evaluations of
the logarithmic derivatives in the encoded space. -/
theorem iteratedLogDeriv_wienerEval_decode (a : ℝ) (ha : 0 < a) (r : ℕ) (θ : ℝ)
    {s : Set ℝ} (hs : IsOpen s) {g : ℝ → ℓ¹(ℤ, ℂ)}
    (hg : ContDiffOn ℝ ∞ g s) {k : ℝ} (hk : k ∈ s) :
    iteratedLogDeriv r (fun q => wienerEval (wienerDecode a (g q)) θ) k =
      wienerEval (wienerDecode a (iteratedLogDeriv r g k)) θ := by
  simpa only [Function.comp_def, wienerEvalCLM_apply] using
    iteratedLogDeriv_clm_comp (wienerEvalCLM a ha θ) hs hg r hk

/-- For a smooth encoded branch, logarithmic and angle derivatives of the
evaluated series commute in every pair of orders. -/
theorem iteratedLogDeriv_iteratedDeriv_wienerEval_decode (a : ℝ) (ha : 0 < a)
    (m r : ℕ) (θ : ℝ) {s : Set ℝ} (hs : IsOpen s) {g : ℝ → ℓ¹(ℤ, ℂ)}
    (hg : ContDiffOn ℝ ∞ g s) {k : ℝ} (hk : k ∈ s) :
    iteratedLogDeriv r (fun q => iteratedDeriv m (wienerEval (wienerDecode a (g q))) θ) k =
      iteratedDeriv m (fun t =>
        iteratedLogDeriv r (fun q => wienerEval (wienerDecode a (g q)) t) k) θ := by
  rw [funext (fun t => iteratedLogDeriv_wienerEval_decode a ha r t hs hg hk)]
  simpa only [wienerAngleEvalCLM_eq_iteratedDeriv] using
    iteratedLogDeriv_wienerAngleEvalCLM a ha m r θ hs hg hk

end NLW
