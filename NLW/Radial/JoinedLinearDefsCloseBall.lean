module

public import NLW.Radial.JoinedLinearDefsSmoothBall
import all NLW.Radial.JoinedLinearDefsBallField
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The average on the ball for small widths

Proposition 5.3, step 3 of the proof (`τ → 0`). On a compact set the derivatives of order at most
`k` of `A_τ f - f` are bounded by `|τ|` times the derivatives of order at most `k + 1` of `f` at the
points of the averages of width at most `|τ|`. The constant is uniform for `|τ| ≤ 1`.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Frame

/-- The coefficients of a vector in the letters of the ball at a point. -/
private noncomputable def letterCoefficient (z : Cell × Cell) : Letters → ℝ
  | Sum.inl i => if i = 0 then z.2.1.1 else z.2.1.2
  | Sum.inr l => z.2.2 l - (∑ k, z.2.2 k * (joinedLinearFrameCoefficient k : Cell → ℝ) z.1) *
      (joinedLinearEulerCoefficient l : Cell → ℝ) z.1

private theorem contDiff_letterCoefficient (j : Letters) :
    ContDiff ℝ ∞ fun z => letterCoefficient z j := by
  have hp (l : Fin 3) : ContDiff ℝ ∞ fun z : Cell × Cell => z.2.2 l :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) l : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd.snd
  match j with
  | Sum.inl i =>
    by_cases hi : i = 0
    · simp only [letterCoefficient, hi, ite_true]
      exact contDiff_snd.fst.fst
    · simp only [letterCoefficient, hi, ite_false]
      exact contDiff_snd.fst.snd
  | Sum.inr l =>
    exact (hp l).sub ((ContDiff.sum fun k _ => (hp k).mul ((joinedSmoothAlgebra_contDiff
      (joinedLinearFrameCoefficient k)).comp contDiff_fst)).mul ((joinedSmoothAlgebra_contDiff
        (joinedLinearEulerCoefficient l)).comp contDiff_fst))

/-- The derivative along a vector in the letters. -/
private theorem fderiv_eq_letters (f : Ball) (z v : Cell) : fderiv ℝ (f : Cell → ℝ) z v =
    ∑ j, letterCoefficient (z, v) j * (joinedLinearBallLetter j f : Cell → ℝ) z := by
  have h₁ : fderiv ℝ (f : Cell → ℝ) z (v.1, 0) =
      v.1.1 * (joinedLinearBallLetter (Sum.inl 0) f : Cell → ℝ) z +
        v.1.2 * (joinedLinearBallLetter (Sum.inl 1) f : Cell → ℝ) z := by
    change _ = v.1.1 * fderiv ℝ (f : Cell → ℝ) z (joinedLinearTorusUnit 0 + 0) +
      v.1.2 * fderiv ℝ (f : Cell → ℝ) z (joinedLinearTorusUnit 1 + 0)
    rw [← smul_eq_mul, ← smul_eq_mul (a := v.1.2), ← map_smul, ← map_smul, ← map_add]
    refine congrArg _ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [joinedLinearTorusUnit]
  have h₂ : fderiv ℝ (f : Cell → ℝ) z (0, v.2) =
      ∑ i, v.2 i * (ballConstantField (ballFrame i) f : Cell → ℝ) z := by
    rw [expand]
    exact sum_congr rfl fun i _ => by rw [constant_apply]
  have h₃ (i : Fin 3) : (ballConstantField (ballFrame i) f : Cell → ℝ) z =
      (joinedLinearFrame i f : Cell → ℝ) z - (joinedLinearFrameCoefficient i : Cell → ℝ) z *
        (ballEulerField f : Cell → ℝ) z :=
    congrArg (fun u : Ball => (u : Cell → ℝ) z) (ballConstantField_eq_frame i f)
  have h₄ : (ballEulerField f : Cell → ℝ) z =
      ∑ l, (joinedLinearEulerCoefficient l : Cell → ℝ) z * (joinedLinearFrame l f : Cell → ℝ) z := by
    rw [ballEulerField_eq_frame]
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  have h₀ : v = (v.1, 0) + (0, v.2) := by simp
  conv_lhs => rw [h₀, map_add, h₁, h₂]
  simp only [h₃, h₄]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  change _ = v.1.1 * _ + v.1.2 * _ + ∑ l, (v.2 l - (∑ k, v.2 k *
    (joinedLinearFrameCoefficient k : Cell → ℝ) z) * (joinedLinearEulerCoefficient l : Cell → ℝ) z) *
      (joinedLinearFrame l f : Cell → ℝ) z
  simp only [Fin.sum_univ_three]
  ring

end Frame

section Integral

/-- The family of the averages, with the width as a variable. -/
private noncomputable def widthFamily (q : Cell × (ℝ × Cell)) : Cell :=
  (q.2.2.1 + q.2.1 • q.1.1, joinedHyperboloidBoost (q.2.1 • q.1.2) (-q.2.2.2))

private theorem contDiff_widthFamily : ContDiff ℝ ∞ widthFamily := by
  have h₁ : ContDiff ℝ ∞ fun q : Cell × (ℝ × Cell) => q.1 := contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun q : Cell × (ℝ × Cell) => q.2 := contDiff_snd
  exact (h₂.snd.fst.add (h₂.fst.smul h₁.fst)).prodMk (contDiff_joinedHyperboloidBoost.comp
    ((h₂.fst.smul h₁.snd).prodMk h₂.snd.snd.neg))

/-- The average of `f` with the kernel `n`, as a function of the width and the point. -/
private noncomputable def widthIntegral (n : Cell × (ℝ × Cell) → ℝ) (f : Ball) (x : ℝ × Cell) : ℝ :=
  ∫ p in joinedLinearBallParameters, n (p, x) * (f : Cell → ℝ) (widthFamily (p, x))

private theorem contDiff_integrand {n : Cell × (ℝ × Cell) → ℝ} (hn : ContDiff ℝ ∞ n) (f : Ball) :
    ContDiff ℝ ∞ fun q : Cell × (ℝ × Cell) => n q * (f : Cell → ℝ) (widthFamily q) :=
  hn.mul ((joinedSmoothAlgebra_contDiff f).comp contDiff_widthFamily)

private theorem contDiff_widthIntegral {n : Cell × (ℝ × Cell) → ℝ} (hn : ContDiff ℝ ∞ n) (f : Ball) :
    ContDiff ℝ ∞ (widthIntegral n f) := by
  have h : ContDiff ℝ ∞ (Function.uncurry fun (x : ℝ × Cell) (p : Cell) =>
      n (p, x) * (f : Cell → ℝ) (widthFamily (p, x))) :=
    (contDiff_integrand hn f).comp (contDiff_snd.prodMk contDiff_fst)
  exact h.parametric_integral isCompact_joinedLinearBallParameters Set.Subset.rfl
    isCompact_joinedLinearBallParameters.measure_lt_top.ne

/-- The derivative of an integral over a compact set of parameters. -/
private theorem fderiv_integral {G : Cell × (ℝ × Cell) → ℝ} (hG : ContDiff ℝ ∞ G) (x r : ℝ × Cell) :
    fderiv ℝ (fun x => ∫ p in joinedLinearBallParameters, G (p, x)) x r =
      ∫ p in joinedLinearBallParameters, fderiv ℝ G (p, x) (0, r) := by
  have hK := isCompact_joinedLinearBallParameters
  have hd : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have hs (p : Cell) (x : ℝ × Cell) : fderiv ℝ (fun x => G (p, x)) x =
      (fderiv ℝ G (p, x)).comp (ContinuousLinearMap.inr ℝ Cell (ℝ × Cell)) :=
    (((hG.differentiable (by simp)) (p, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := (volume : Measure Cell))
    (x₀ := x) (u := Set.univ) (k := joinedLinearBallParameters) (s := joinedLinearBallParameters)
    (F := fun x p => G (p, x)) univ_mem hK hK.measurableSet hK.measure_lt_top.ne Set.Subset.rfl
    (hG.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    (fun p _ => ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).differentiableOn) (by
      simp only [hs]
      exact ((hd.comp (continuous_snd.prodMk continuous_fst)).clm_comp continuous_const).continuousOn)
  rw [h.fderiv, ContinuousLinearMap.integral_apply]
  · exact integral_congr_ae (Eventually.of_forall fun p => congrArg (fun L => L r) (hs p x))
  · simp only [hs]
    exact ((hd.comp (continuous_id.prodMk continuous_const)).clm_comp
      continuous_const).continuousOn.integrableOn_compact hK

/-- The derivative of an average along a vector field on the width and the point is a sum of averages
of the function and of its derivatives along the letters. -/
private theorem exists_widthIntegral_fderiv {n : Cell × (ℝ × Cell) → ℝ} (hn : ContDiff ℝ ∞ n)
    {R : ℝ × Cell → ℝ × Cell} (hR : ContDiff ℝ ∞ R) :
    ∃ (n₀ : Cell × (ℝ × Cell) → ℝ) (n₁ : Letters → Cell × (ℝ × Cell) → ℝ), ContDiff ℝ ∞ n₀ ∧
      (∀ j, ContDiff ℝ ∞ (n₁ j)) ∧ ∀ (f : Ball) (x : ℝ × Cell),
        fderiv ℝ (widthIntegral n f) x (R x) = widthIntegral n₀ f x +
          ∑ j, widthIntegral (n₁ j) (joinedLinearBallLetter j f) x := by
  have hK := isCompact_joinedLinearBallParameters
  have hdn : ContDiff ℝ ∞ (fderiv ℝ n) := hn.fderiv_right (m := ∞) (by simp)
  have hdΦ : ContDiff ℝ ∞ (fderiv ℝ widthFamily) :=
    contDiff_widthFamily.fderiv_right (m := ∞) (by simp)
  have hR' : ContDiff ℝ ∞ fun q : Cell × (ℝ × Cell) => ((0, R q.2) : Cell × (ℝ × Cell)) :=
    contDiff_const.prodMk (hR.comp contDiff_snd)
  let n₀ : Cell × (ℝ × Cell) → ℝ := fun q => fderiv ℝ n q (0, R q.2)
  let n₁ : Letters → Cell × (ℝ × Cell) → ℝ := fun j q =>
    n q * letterCoefficient (widthFamily q, fderiv ℝ widthFamily q (0, R q.2)) j
  have hn₀ : ContDiff ℝ ∞ n₀ := hdn.clm_apply hR'
  have hn₁ (j) : ContDiff ℝ ∞ (n₁ j) := hn.mul ((contDiff_letterCoefficient j).comp
    (contDiff_widthFamily.prodMk (hdΦ.clm_apply hR')))
  refine ⟨n₀, n₁, hn₀, hn₁, fun f x => ?_⟩
  have hi {G : Cell × (ℝ × Cell) → ℝ} (hG : ContDiff ℝ ∞ G) :
      IntegrableOn (fun p => G (p, x)) joinedLinearBallParameters :=
    (hG.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hK
  have h₁ := fderiv_integral (contDiff_integrand hn f) x (R x)
  refine h₁.trans ?_
  have h₂ (p : Cell) : fderiv ℝ (fun q => n q * (f : Cell → ℝ) (widthFamily q)) (p, x) (0, R x) =
      n₀ (p, x) * (f : Cell → ℝ) (widthFamily (p, x)) +
        ∑ j, n₁ j (p, x) * (joinedLinearBallLetter j f : Cell → ℝ) (widthFamily (p, x)) := by
    have hf := joinedSmoothAlgebra_contDiff f
    have d₁ := (hn.differentiable (by simp)) (p, x)
    have d₂ := ((hf.comp contDiff_widthFamily).differentiable (by simp)) (p, x)
    have d₃ : fderiv ℝ ((f : Cell → ℝ) ∘ widthFamily) (p, x) (0, R x) =
        fderiv ℝ (f : Cell → ℝ) (widthFamily (p, x)) (fderiv ℝ widthFamily (p, x) (0, R x)) :=
      congrArg (fun L => L (0, R x)) (((hf.differentiable (by simp)) _).hasFDerivAt.comp (p, x)
        ((contDiff_widthFamily.differentiable (by simp)) (p, x)).hasFDerivAt).fderiv
    have d₄ : fderiv ℝ (fun q => n q * (f : Cell → ℝ) (widthFamily q)) (p, x) (0, R x) =
        n (p, x) * fderiv ℝ ((f : Cell → ℝ) ∘ widthFamily) (p, x) (0, R x) +
          (f : Cell → ℝ) (widthFamily (p, x)) * fderiv ℝ n (p, x) (0, R x) :=
      congrArg (fun L => L (0, R x)) (fderiv_mul d₁ d₂)
    rw [d₄, d₃, fderiv_eq_letters, mul_sum, add_comm, mul_comm ((f : Cell → ℝ) _)]
    exact congrArg _ (sum_congr rfl fun j _ => (mul_assoc _ _ _).symm)
  simp only [h₂]
  rw [integral_add (hi (contDiff_integrand hn₀ f)) (integrable_finsetSum _ fun j _ =>
    hi (contDiff_integrand (hn₁ j) _)), integral_finsetSum _ fun j _ =>
      hi (contDiff_integrand (hn₁ j) _)]
  rfl

private theorem exists_widthIntegral_le {n : Cell × (ℝ × Cell) → ℝ} (hn : ContDiff ℝ ∞ n)
    {Q : Set Cell} (hQ : IsCompact Q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Ball) (s : ℝ), |s| ≤ 1 → ∀ w ∈ Q,
      ∀ B : ℝ, 0 ≤ B → (∀ p ∈ joinedLinearBallParameters,
        |(f : Cell → ℝ) (widthFamily (p, s, w))| ≤ B) → |widthIntegral n f (s, w)| ≤ C * B := by
  have hK := isCompact_joinedLinearBallParameters
  obtain ⟨C, hC⟩ := (hK.prod ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    hQ)).exists_bound_of_continuousOn hn.continuous.continuousOn
  refine ⟨max C 0 * (volume : Measure Cell).real joinedLinearBallParameters,
    mul_nonneg (le_max_right _ _) measureReal_nonneg, fun f s hs w hw B hB h => ?_⟩
  have h₁ := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Cell))
    (s := joinedLinearBallParameters) (C := max C 0 * B)
    (f := fun p => n (p, s, w) * (f : Cell → ℝ) (widthFamily (p, s, w))) hK.measure_lt_top
    fun p hp => by
      rw [norm_mul]
      exact mul_le_mul ((hC (p, s, w) ⟨hp, abs_le.1 hs, hw⟩).trans (le_max_left _ _)) (h p hp)
        (norm_nonneg _) (le_max_right _ _)
  refine h₁.trans_eq ?_
  ring

end Integral

section Difference

/-- The average of `f` of width `t` with the kernel `n`, as a function on the ball. -/
private noncomputable def widthSlice {n : Cell × (ℝ × Cell) → ℝ} (hn : ContDiff ℝ ∞ n) (f : Ball)
    (t : ℝ) : Ball := ⟨fun w => widthIntegral n f (t, w), mem_joinedSmoothAlgebra
      ((contDiff_widthIntegral hn f).comp (contDiff_const.prodMk contDiff_id))⟩

private theorem widthIntegral_sub_le {n : Cell × (ℝ × Cell) → ℝ} (hn : ContDiff ℝ ∞ n)
    {Q : Set Cell} (hQ : IsCompact Q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Ball) (τ : ℝ), |τ| ≤ 1 → ∀ w ∈ Q,
      ∀ B : ℝ, 0 ≤ B → (∀ s : ℝ, |s| ≤ |τ| → ∀ p ∈ joinedLinearBallParameters,
        smallJet (joinedLinearPoint (widthFamily (p, s, w))) joinedLinearBallLetter 1 f ≤ B) →
          |widthIntegral n f (τ, w) - widthIntegral n f (0, w)| ≤ C * |τ| * B := by
  obtain ⟨n₀, n₁, hn₀, hn₁, h⟩ := exists_widthIntegral_fderiv hn
    (R := fun _ => ((1 : ℝ), (0 : Cell))) contDiff_const
  obtain ⟨C₀, hC₀, h₀⟩ := exists_widthIntegral_le hn₀ hQ
  choose C hC h₁ using fun j => exists_widthIntegral_le (hn₁ j) hQ
  refine ⟨C₀ + ∑ j, C j, add_nonneg hC₀ (sum_nonneg fun j _ => hC j), fun f τ hτ w hw B hB hf => ?_⟩
  have hline (s : ℝ) : HasDerivAt (fun s : ℝ => widthIntegral n f (s, w))
      (fderiv ℝ (widthIntegral n f) (s, w) (1, 0)) s := by
    have h₁ := (((contDiff_widthIntegral hn f).differentiable (by simp)) (s, w)).hasFDerivAt
    have h₂ : HasDerivAt (fun s : ℝ => ((s, w) : ℝ × Cell)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s w)
    exact h₁.comp_hasDerivAt s h₂
  have hb (s : ℝ) (hs : s ∈ Set.Icc (-|τ|) |τ|) :
      ‖fderiv ℝ (widthIntegral n f) (s, w) (1, 0)‖ ≤ (C₀ + ∑ j, C j) * B := by
    have hs' : |s| ≤ |τ| := abs_le.2 hs
    rw [h f (s, w), add_mul, sum_mul]
    refine (norm_add_le _ _).trans (add_le_add (h₀ f s (hs'.trans hτ) w hw B hB fun p hp =>
      (le_smallJet (joinedLinearPoint _) joinedLinearBallLetter 1 f).trans (hf s hs' p hp))
        ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)))
    exact h₁ j _ s (hs'.trans hτ) w hw B hB fun p hp =>
      (smallJet_field_le (joinedLinearPoint _) joinedLinearBallLetter 0 j f).trans (hf s hs' p hp)
  have hm := (convex_Icc (-|τ|) |τ|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hline s).hasDerivWithinAt) hb (x := 0) (y := τ)
    ⟨neg_nonpos.2 (abs_nonneg _), abs_nonneg _⟩ (abs_le.1 le_rfl)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  refine hm.trans_eq ?_
  ring

private theorem widthSlice_jet_sub_le {Q : Set Cell} (hQ : IsCompact Q) (k : ℕ)
    {n : Cell × (ℝ × Cell) → ℝ} (hn : ContDiff ℝ ∞ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Ball) (τ : ℝ), |τ| ≤ 1 → ∀ w ∈ Q, ∀ B : ℝ, 0 ≤ B →
      (∀ s : ℝ, |s| ≤ |τ| → ∀ p ∈ joinedLinearBallParameters, smallJet (joinedLinearPoint
        (widthFamily (p, s, w))) joinedLinearBallLetter (k + 1) f ≤ B) →
      smallJet (joinedLinearPoint w) joinedLinearBallLetter k (widthSlice hn f τ - widthSlice hn f 0) ≤
        C * |τ| * B := by
  induction k generalizing n with
  | zero => exact widthIntegral_sub_le hn hQ
  | succ k ih =>
    choose X _ hX _ hD _ using fun j => joinedLinearLift_ballLetter (one_ne_zero (α := ℝ)) j
    choose n₀ n₁ hn₀ hn₁ h using fun j => exists_widthIntegral_fderiv hn
      (R := fun x : ℝ × Cell => ((0 : ℝ), X j x.2)) (contDiff_const.prodMk ((hX j).comp contDiff_snd))
    have hletter (j : Letters) (f : Ball) (t : ℝ) : joinedLinearBallLetter j (widthSlice hn f t) =
        widthSlice (hn₀ j) f t + ∑ l, widthSlice (hn₁ j l) (joinedLinearBallLetter l f) t :=
      Subtype.ext <| funext fun w => by
        have h₁ := (((contDiff_widthIntegral hn f).differentiable (by simp)) (t, w)).hasFDerivAt.comp w
          (hasFDerivAt_prodMk_right t w)
        have h₂ : fderiv ℝ (widthSlice hn f t : Cell → ℝ) w (X j w) =
            fderiv ℝ (widthIntegral n f) (t, w) (0, X j w) := congrArg (fun L => L (X j w)) h₁.fderiv
        rw [hD, h₂, h j f (t, w)]
        change _ = widthIntegral (n₀ j) f (t, w) +
          (∑ l, widthSlice (hn₁ j l) (joinedLinearBallLetter l f) t : Ball).1 w
        simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        rfl
    obtain ⟨C, hC, h'⟩ := widthIntegral_sub_le hn hQ
    choose C₀ hC₀ h₀ using fun j => ih (hn₀ j)
    choose C₁ hC₁ h₁ using fun j l => ih (hn₁ j l)
    refine ⟨C + ∑ j, (C₀ j + ∑ l, C₁ j l), add_nonneg hC (sum_nonneg fun j _ =>
      add_nonneg (hC₀ j) (sum_nonneg fun l _ => hC₁ j l)), fun f τ hτ w hw B hB hf => ?_⟩
    have hf' (m : ℕ) (hm : m ≤ k + 2) (s : ℝ) (hs : |s| ≤ |τ|) (p) (hp : p ∈ joinedLinearBallParameters) :
        smallJet (joinedLinearPoint (widthFamily (p, s, w))) joinedLinearBallLetter m f ≤ B :=
      (smallJet_mono _ _ hm f).trans (hf s hs p hp)
    rw [add_mul, add_mul, sum_mul, sum_mul]
    refine add_le_add (h' f τ hτ w hw B hB (hf' 1 (by omega))) (sum_le_sum fun j _ => ?_)
    have he : joinedLinearBallLetter j (widthSlice hn f τ - widthSlice hn f 0) =
        (widthSlice (hn₀ j) f τ - widthSlice (hn₀ j) f 0) +
          ∑ l, (widthSlice (hn₁ j l) (joinedLinearBallLetter l f) τ -
            widthSlice (hn₁ j l) (joinedLinearBallLetter l f) 0) := by
      rw [map_sub, hletter, hletter, sum_sub_distrib]
      abel
    rw [he, add_mul, add_mul, sum_mul, sum_mul]
    refine (smallJet_add_le _ _ _ _ _).trans (add_le_add (h₀ j f τ hτ w hw B hB
      (hf' (k + 1) (by omega))) ((smallJet_sum_le _ _ _ _ _).trans (sum_le_sum fun l _ => ?_)))
    exact h₁ j l _ τ hτ w hw B hB fun s hs p hp =>
      (smallJet_field_le _ joinedLinearBallLetter (k + 1) l f).trans (hf s hs p hp)

/-- Proposition 5.3, step 3 of the proof, `τ → 0`: the average on the ball differs from the identity
by `O(|τ|)` with a loss of one derivative, uniformly for `|τ| ≤ 1` on a compact set. -/
theorem exists_joinedLinearBallAverage_sub_le {Q : Set Cell} (hQ : IsCompact Q) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Ball) (τ : ℝ), |τ| ≤ 1 → ∀ w ∈ Q, ∀ B : ℝ, 0 ≤ B →
      (∀ s : ℝ, |s| ≤ |τ| → ∀ p ∈ joinedLinearBallParameters, smallJet (joinedLinearPoint
        (joinedLinearBallFamily s (p, w))) joinedLinearBallLetter (k + 1) f ≤ B) →
      smallJet (joinedLinearPoint w) joinedLinearBallLetter k (joinedLinearBallAverage τ f - f) ≤
        C * |τ| * B := by
  obtain ⟨m, hm, -, h⟩ := exists_joinedLinearBallAverage_eq_integral
  have hn : ContDiff ℝ ∞ fun q : Cell × (ℝ × Cell) => m q.1 := hm.comp contDiff_fst
  obtain ⟨C, hC, h'⟩ := widthSlice_jet_sub_le hQ k hn
  refine ⟨C, hC, fun f τ hτ w hw B hB hf => ?_⟩
  have hs (t : ℝ) : widthSlice hn f t = joinedLinearBallAverage t f :=
    Subtype.ext <| funext fun w => (h t f w).symm
  have h₀ : joinedLinearBallAverage 0 f = f :=
    congrArg (fun T : Ball →ₗ[ℝ] Ball => T f) joinedLinearBallAverage_zero
  have h₁ := h' f τ hτ w hw B hB hf
  rwa [hs, hs, h₀] at h₁

/-- The averages on the ball of width at most one are bounded by the supremum of the function,
uniformly on a compact set. -/
theorem exists_joinedLinearBallAverage_le {Q : Set Cell} (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Ball) (τ : ℝ), |τ| ≤ 1 → ∀ w ∈ Q, ∀ B : ℝ, 0 ≤ B →
      (∀ p ∈ joinedLinearBallParameters, |(f : Cell → ℝ) (joinedLinearBallFamily τ (p, w))| ≤ B) →
        |(joinedLinearBallAverage τ f : Cell → ℝ) w| ≤ C * B := by
  obtain ⟨m, hm, -, h⟩ := exists_joinedLinearBallAverage_eq_integral
  have hn : ContDiff ℝ ∞ fun q : Cell × (ℝ × Cell) => m q.1 := hm.comp contDiff_fst
  obtain ⟨C, hC, h'⟩ := exists_widthIntegral_le hn hQ
  refine ⟨C, hC, fun f τ hτ w hw B hB hf => ?_⟩
  rw [h τ f w]
  exact h' f τ hτ w hw B hB hf

end Difference

end NLW
