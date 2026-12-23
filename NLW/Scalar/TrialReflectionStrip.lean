module

public import NLW.Scalar.TrialReflectionProduct
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Ring

/-!
# Product reflection on finite strips

The reflected strip samples an interior strip at most `k + 1` times as wide.
The estimates use full Fréchet jets and therefore control mixed directions.
The same formula applies when regularity is available only on a closed interior strip.
-/

public section

noncomputable section

open Set Filter
open scoped BigOperators ContDiff Topology

namespace NLW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closed product strip between the two given normal coordinates. -/
@[expose] def trialReflectionStrip (E : Type*) (a b : ℝ) : Set (ℝ × E) :=
  Icc a b ×ˢ univ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Membership in the product strip is determined by the normal coordinate. -/
@[simp] theorem mem_trialReflectionStrip {a b : ℝ} {x : ℝ × E} :
    x ∈ trialReflectionStrip E a b ↔ x.1 ∈ Icc a b :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩

private theorem strip_right_endpoint_lt {k : ℕ} {a b r : ℝ}
    (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b) : a < b :=
  (lt_add_of_pos_right a (mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) hr)).trans_le hb

private theorem uniqueDiffOn_strip {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (trialReflectionStrip E a b) :=
  (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ

omit [NormedSpace ℝ E] in
private theorem isClosed_strip (a b : ℝ) : IsClosed (trialReflectionStrip E a b) :=
  isClosed_Icc.prod isClosed_univ

/-- The jet norm constant is the sum of the absolute weights times the absolute
reflection slopes to the jet order. -/
@[expose] def trialReflectionJetConstant (k j : ℕ) : ℝ :=
  ∑ i : Fin (k + 1), |trialReflectionWeight i| * |trialReflectionNode i| ^ j

private theorem one_le_abs_trialReflectionNode {k : ℕ} (i : Fin (k + 1)) :
    1 ≤ |trialReflectionNode i| := by
  rw [trialReflectionNode, abs_neg, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- The order-`k` constant can be used simultaneously for all jet orders through `k`. -/
theorem trialReflectionJetConstant_mono (k : ℕ) : Monotone (trialReflectionJetConstant k) := by
  intro j l hjl
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_abs_trialReflectionNode i) hjl) (abs_nonneg _)

/-- The linear reflection expands the product norm by at most its absolute normal slope. -/
theorem norm_trialReflectionProdLinear_le {k : ℕ} (i : Fin (k + 1)) :
    ‖trialReflectionProdLinear E i‖ ≤ |trialReflectionNode i| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro x
  rw [trialReflectionProdLinear_apply, norm_prod_le_iff]
  exact ⟨by rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _),
    (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_abs_trialReflectionNode i))⟩

private theorem norm_reflected_jet_sum_le {k j : ℕ} (A : Fin (k + 1) → (ℝ × E) [×j]→L[ℝ] F)
    {M : ℝ} (hM : ∀ i, ‖A i‖ ≤ M) :
    ‖∑ i : Fin (k + 1), trialReflectionWeight i •
        (A i).compContinuousLinearMap (fun _ ↦ trialReflectionProdLinear E i)‖ ≤
      trialReflectionJetConstant k j * M := by
  rw [trialReflectionJetConstant, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ‖A i‖ * ‖trialReflectionProdLinear E i‖ ^ j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (A i).norm_compContinuousLinearMap_le (fun _ ↦ trialReflectionProdLinear E i)
    _ ≤ M * |trialReflectionNode i| ^ j :=
      mul_le_mul (hM i) (pow_le_pow_left₀ (norm_nonneg _) (norm_trialReflectionProdLinear_le i) _)
        (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hM i))
    _ = |trialReflectionNode i| ^ j * M := mul_comm ..

/-- For halfspace data, an order-`j` bound on the wider interior strip controls the
full order-`j` jet on the reflected strip of width `r`, including the seam. -/
theorem norm_iteratedFDeriv_trialReflectionProduct_strip_le {k j : ℕ} (hj : j ≤ k)
    {a r M : ℝ} {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionHalfspace E a))
    {x : ℝ × E} (hx : x ∈ trialReflectionStrip E (a - r) a)
    (hM : ∀ y ∈ trialReflectionStrip E a (a + ((k : ℝ) + 1) * r),
      ‖iteratedFDerivWithin ℝ j f (trialReflectionHalfspace E a) y‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (trialReflectionProduct k a f) x‖ ≤ trialReflectionJetConstant k j * M := by
  have ht := mem_trialReflectionStrip.mp hx
  rw [iteratedFDeriv_trialReflectionProduct_left hj hf ht.2]
  exact norm_reflected_jet_sum_le _ fun i ↦
    hM _ (mem_trialReflectionStrip.mpr (trialReflectionTime_mem_Icc i ht))

/-- A uniform value bound on the sampled strip also bounds the reflected values,
with the order-zero constant and no regularity assumption. -/
theorem norm_trialReflectionProduct_strip_le {k : ℕ} {a r M : ℝ} {f : ℝ × E → F}
    {x : ℝ × E} (hx : x ∈ trialReflectionStrip E (a - r) a)
    (hM : ∀ y ∈ trialReflectionStrip E a (a + ((k : ℝ) + 1) * r), ‖f y‖ ≤ M) :
    ‖trialReflectionProduct k a f x‖ ≤ trialReflectionJetConstant k 0 * M := by
  have ht := mem_trialReflectionStrip.mp hx
  rw [trialReflectionProduct_eq_sum_of_le ht.2, trialReflectionJetConstant, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left
    (hM _ (mem_trialReflectionStrip.mpr (trialReflectionTime_mem_Icc i ht))) (abs_nonneg _)

/-- A tangential translation that is a period throughout the wider interior strip
is also a period throughout the reflected strip. -/
theorem trialReflectionProduct_periodic_on_strip {k : ℕ} {a r : ℝ}
    {f : ℝ × E → F} {p : E}
    (hp : ∀ t ∈ Icc a (a + ((k : ℝ) + 1) * r), Function.Periodic (fun e ↦ f (t, e)) p)
    {t : ℝ} (ht : t ∈ Icc (a - r) a) :
    Function.Periodic (fun e ↦ trialReflectionProduct k a f (t, e)) p := by
  intro e
  change trialReflectionProduct k a f (t, e + p) = trialReflectionProduct k a f (t, e)
  rw [trialReflectionProduct_eq_sum_of_le (x := (t, e + p)) ht.2,
    trialReflectionProduct_eq_sum_of_le (x := (t, e)) ht.2]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (trialReflectionWeight i • ·) (hp _ (trialReflectionTime_mem_Icc i ht) e)

/-- A global tangential period of the halfspace data is a period of the extension
on every normal slice. -/
theorem trialReflectionProduct_periodic {k : ℕ} {a : ℝ} {f : ℝ × E → F} {p : E}
    (hp : ∀ t ∈ Ici a, Function.Periodic (fun e ↦ f (t, e)) p) (t : ℝ) :
    Function.Periodic (fun e ↦ trialReflectionProduct k a f (t, e)) p := by
  by_cases ht : a ≤ t
  · intro e
    change trialReflectionProduct k a f (t, e + p) = trialReflectionProduct k a f (t, e)
    rw [trialReflectionProduct_eq_of_le (x := (t, e + p)) ht,
      trialReflectionProduct_eq_of_le (x := (t, e)) ht]
    exact hp t ht e
  · exact trialReflectionProduct_periodic_on_strip (r := a - t) (fun s hs ↦ hp s hs.1)
      ⟨by rw [sub_sub_cancel], le_of_not_ge ht⟩


/-- If a period is specified only on the closed input strip, it persists throughout
the joined strip whenever all reflection nodes lie within the input strip. -/
theorem trialReflectionProduct_periodic_on_joined_strip {k : ℕ} {a b r : ℝ}
    (hb : a + ((k : ℝ) + 1) * r ≤ b) {f : ℝ × E → F} {p : E}
    (hp : ∀ t ∈ Icc a b, Function.Periodic (fun e ↦ f (t, e)) p)
    {t : ℝ} (ht : t ∈ Icc (a - r) b) :
    Function.Periodic (fun e ↦ trialReflectionProduct k a f (t, e)) p := by
  by_cases ha : a ≤ t
  · intro e
    change trialReflectionProduct k a f (t, e + p) = trialReflectionProduct k a f (t, e)
    rw [trialReflectionProduct_eq_of_le (x := (t, e + p)) ha,
      trialReflectionProduct_eq_of_le (x := (t, e)) ha]
    exact hp t ⟨ha, ht.2⟩ e
  · exact trialReflectionProduct_periodic_on_strip
      (fun t ht ↦ hp t ⟨ht.1, ht.2.trans hb⟩) ⟨ht.1, le_of_not_ge ha⟩

/-- On the joined strip, the reflection depends only on the restriction of the
input to its closed strip. -/
theorem trialReflectionProduct_strip_eqOn {k : ℕ} {a b r : ℝ}
    (hb : a + ((k : ℝ) + 1) * r ≤ b) {f g : ℝ × E → F}
    (hfg : EqOn f g (trialReflectionStrip E a b)) :
    EqOn (trialReflectionProduct k a f) (trialReflectionProduct k a g)
      (trialReflectionStrip E (a - r) b) := by
  intro x hx
  have ht := mem_trialReflectionStrip.mp hx
  rcases le_total a x.1 with ha | ha
  · rw [trialReflectionProduct_eq_of_le ha, trialReflectionProduct_eq_of_le ha]
    exact hfg (mem_trialReflectionStrip.mpr ⟨ha, ht.2⟩)
  · rw [trialReflectionProduct_eq_sum_of_le ha, trialReflectionProduct_eq_sum_of_le ha]
    apply Finset.sum_congr rfl
    intro i _
    have hi := trialReflectionTime_mem_Icc i ⟨ht.1, ha⟩
    exact congrArg (trialReflectionWeight i • ·)
      (hfg (mem_trialReflectionStrip.mpr ⟨hi.1, hi.2.trans hb⟩))

private def stripReflectionAffine {k : ℕ} (a : ℝ) (i : Fin (k + 1)) :
    (ℝ × E) →ᴬ[ℝ] (ℝ × E) :=
  (trialReflectionProdLinear E i).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (ℝ × E) (a - trialReflectionNode i * a, 0)

private theorem stripReflectionAffine_apply {k : ℕ} (a : ℝ) (i : Fin (k + 1)) (x : ℝ × E) :
    stripReflectionAffine a i x = (trialReflectionTime a i x.1, x.2) := by
  rw [stripReflectionAffine, ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const,
    ContinuousLinearMap.coe_toContinuousAffineMap, trialReflectionProdLinear_apply]
  apply Prod.ext
  · change trialReflectionNode i * x.1 + (a - trialReflectionNode i * a) =
      a + trialReflectionNode i * (x.1 - a)
    ring
  · exact add_zero x.2

private theorem stripReflectionAffine_contLinear {k : ℕ} (a : ℝ) (i : Fin (k + 1)) :
    (stripReflectionAffine (E := E) a i).contLinear = trialReflectionProdLinear E i := by
  simp [stripReflectionAffine]

private theorem stripReflectionAffine_mapsTo {k : ℕ} {a b r : ℝ}
    (hb : a + ((k : ℝ) + 1) * r ≤ b) (i : Fin (k + 1)) :
    MapsTo (stripReflectionAffine a i) (trialReflectionStrip E (a - r) a)
      (trialReflectionStrip E a b) := by
  intro x hx
  rw [stripReflectionAffine_apply, mem_trialReflectionStrip]
  have ht := trialReflectionTime_mem_Icc i (mem_trialReflectionStrip.mp hx)
  exact ⟨ht.1, ht.2.trans hb⟩

private def stripReflectionJet {k : ℕ} (a b : ℝ) (f : ℝ × E → F) (x : ℝ × E) :
    FormalMultilinearSeries ℝ (ℝ × E) F := fun j ↦
  ∑ i : Fin (k + 1), trialReflectionWeight i •
    (iteratedFDerivWithin ℝ j f (trialReflectionStrip E a b)
      (trialReflectionTime a i x.1, x.2)).compContinuousLinearMap
        (fun _ ↦ trialReflectionProdLinear E i)

private theorem stripReflectionJet_at_seam {k j : ℕ} (hj : j ≤ k) {a b : ℝ}
    {f : ℝ × E → F} {x : ℝ × E} (hx : x.1 = a) :
    stripReflectionJet (k := k) a b f x j =
      iteratedFDerivWithin ℝ j f (trialReflectionStrip E a b) x := by
  have ht (i : Fin (k + 1)) : trialReflectionTime a i x.1 = x.1 := by
    simp only [trialReflectionTime, hx, sub_self, mul_zero, add_zero]
  simp only [stripReflectionJet, ht, Prod.mk.eta]
  exact sum_trialReflectionWeight_smul_comp_prodLinear hj _

private theorem hasFTaylorSeriesUpToOn_reflected_strip {k : ℕ} {a b r : ℝ}
    (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b)) :
    HasFTaylorSeriesUpToOn (k : ℕ∞ω) (trialReflectionProduct k a f)
      (stripReflectionJet (k := k) a b f)
      (trialReflectionStrip E (a - r) a) := by
  have ha := strip_right_endpoint_lt hr hb
  have hl : UniqueDiffOn ℝ (trialReflectionStrip E (a - r) a) :=
    uniqueDiffOn_strip (sub_lt_self _ hr)
  have hcomp (i : Fin (k + 1)) := ((hf.ftaylorSeriesWithin (uniqueDiffOn_strip ha)).comp_continuousAffineMap
    (stripReflectionAffine (E := E) a i)).mono (stripReflectionAffine_mapsTo hb i)
  let g : ℝ × E → F := fun x ↦ ∑ i : Fin (k + 1),
    trialReflectionWeight i • (f ∘ stripReflectionAffine a i) x
  have hg : ContDiffOn ℝ k g (trialReflectionStrip E (a - r) a) :=
    ContDiffOn.sum fun i _ ↦ (hcomp i).contDiffOn.const_smul _
  have heq : EqOn (trialReflectionProduct k a f) g (trialReflectionStrip E (a - r) a) := by
    intro x hx
    rw [trialReflectionProduct_eq_sum_of_le (mem_trialReflectionStrip.mp hx).2]
    simp only [g, Function.comp_apply, stripReflectionAffine_apply]
  refine ((hg.ftaylorSeriesWithin hl).congr heq).congr_series ?_
  intro j hj x hx
  have hsum := iteratedFDerivWithin_fun_sum_apply
      (f := fun i : Fin (k + 1) ↦ trialReflectionWeight i • (f ∘ stripReflectionAffine a i))
      (u := Finset.univ) hl hx
      (fun i _ ↦ (((hcomp i).contDiffOn.of_le hj) x hx).const_smul (trialReflectionWeight i))
  change iteratedFDerivWithin ℝ j g _ x = stripReflectionJet (k := k) a b f x j
  dsimp only [g, stripReflectionJet]
  simp only [Pi.smul_apply] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDerivWithin_const_smul_apply (((hcomp i).contDiffOn.of_le hj) x hx) hl hx,
    ← (hcomp i).eq_iteratedFDerivWithin_of_uniqueDiffOn hj hl hx]
  simp only [ftaylorSeriesWithin, stripReflectionAffine_apply,
    stripReflectionAffine_contLinear]

private def stripReflectionTaylor (k : ℕ) (a b : ℝ) (f : ℝ × E → F) (x : ℝ × E) :
    FormalMultilinearSeries ℝ (ℝ × E) F :=
  if a ≤ x.1 then ftaylorSeriesWithin ℝ f (trialReflectionStrip E a b) x
  else stripReflectionJet (k := k) a b f x

private theorem stripReflectionTaylor_right {k j : ℕ} {a b : ℝ} {f : ℝ × E → F}
    {x : ℝ × E} (hx : a ≤ x.1) :
    stripReflectionTaylor k a b f x j = iteratedFDerivWithin ℝ j f (trialReflectionStrip E a b) x := by
  rw [stripReflectionTaylor, ite_eq_left hx]
  rfl

private theorem stripReflectionTaylor_left {k j : ℕ} (hj : j ≤ k) {a b : ℝ} {f : ℝ × E → F}
    {x : ℝ × E} (hx : x.1 ≤ a) :
    stripReflectionTaylor k a b f x j = stripReflectionJet (k := k) a b f x j := by
  rcases hx.lt_or_eq with hx | hx
  · simp only [stripReflectionTaylor, ite_eq_right hx.not_ge]
  · rw [stripReflectionTaylor_right hx.ge, stripReflectionJet_at_seam hj hx]

private theorem hasFTaylorSeriesUpToOn_union_closed {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ∞ω} {g : D → F}
    {p : D → FormalMultilinearSeries ℝ D F} {s t : Set D}
    (hs : IsClosed s) (ht : IsClosed t)
    (hleft : HasFTaylorSeriesUpToOn n g p s) (hright : HasFTaylorSeriesUpToOn n g p t) :
    HasFTaylorSeriesUpToOn n g p (s ∪ t) := by
  constructor
  · intro x hx
    exact hx.elim (hleft.zero_eq x) (hright.zero_eq x)
  · intro j hj x hx
    by_cases hxs : x ∈ s
    · by_cases hxt : x ∈ t
      · exact (hleft.fderivWithin j hj x hxs).union (hright.fderivWithin j hj x hxt)
      · refine (hleft.fderivWithin j hj x hxs).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (ht.isOpen_compl.mem_nhds hxt)] with y hy hyt
        exact hy.resolve_right hyt
    · refine (hright.fderivWithin j hj x (hx.resolve_left hxs)).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hs.isOpen_compl.mem_nhds hxs)] with y hy hys
      exact hy.resolve_left hys
  · intro j hj
    exact (continuousOn_union_iff_of_isClosed hs ht).mpr ⟨hleft.cont j hj, hright.cont j hj⟩

private theorem hasFTaylorSeriesUpToOn_trialReflectionProduct_strip {k : ℕ} {a b r : ℝ}
    (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b)) :
    HasFTaylorSeriesUpToOn (k : ℕ∞ω) (trialReflectionProduct k a f)
      (stripReflectionTaylor k a b f) (trialReflectionStrip E (a - r) b) := by
  have ha := strip_right_endpoint_lt hr hb
  have hl := (hasFTaylorSeriesUpToOn_reflected_strip hr hb hf).congr_series
    (q := stripReflectionTaylor k a b f)
    (fun _ hj _ hx ↦ (stripReflectionTaylor_left (Nat.cast_le.mp hj) (mem_trialReflectionStrip.mp hx).2).symm)
  have hright := ((hf.ftaylorSeriesWithin (uniqueDiffOn_strip ha)).congr
    (f₁ := trialReflectionProduct k a f)
    (fun _ hx ↦ trialReflectionProduct_eq_of_le (mem_trialReflectionStrip.mp hx).1)).congr_series
    (q := stripReflectionTaylor k a b f)
    (fun _ _ _ hx ↦ (stripReflectionTaylor_right (mem_trialReflectionStrip.mp hx).1).symm)
  rw [trialReflectionStrip, ← Icc_union_Icc_eq_Icc (sub_le_self a hr.le) ha.le, union_prod]
  exact hasFTaylorSeriesUpToOn_union_closed (isClosed_strip _ _) (isClosed_strip _ _) hl hright

/-- Closed-strip `C^k` data reflect to `C^k` on the joined closed strip, provided
all reflection nodes stay inside the input strip. -/
theorem contDiffOn_trialReflectionProduct_strip {k : ℕ} {a b r : ℝ}
    (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b)) :
    ContDiffOn ℝ k (trialReflectionProduct k a f) (trialReflectionStrip E (a - r) b) := by
  simpa only [WithTop.coe_natCast] using
    (hasFTaylorSeriesUpToOn_trialReflectionProduct_strip hr hb hf).contDiffOn

/-- On the reflected strip, the full jet within the joined strip is given by the
sum of interior jets composed in each slot with the linear reflections. -/
theorem iteratedFDerivWithin_trialReflectionProduct_strip_left {k j : ℕ} (hj : j ≤ k)
    {a b r : ℝ} (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b))
    {x : ℝ × E} (hx : x ∈ trialReflectionStrip E (a - r) a) :
    iteratedFDerivWithin ℝ j (trialReflectionProduct k a f) (trialReflectionStrip E (a - r) b) x =
      ∑ i : Fin (k + 1), trialReflectionWeight i •
        (iteratedFDerivWithin ℝ j f (trialReflectionStrip E a b)
          (trialReflectionTime a i x.1, x.2)).compContinuousLinearMap
            (fun _ ↦ trialReflectionProdLinear E i) := by
  have ha := strip_right_endpoint_lt hr hb
  have ht := mem_trialReflectionStrip.mp hx
  have hx' : x ∈ trialReflectionStrip E (a - r) b := mem_trialReflectionStrip.mpr ⟨ht.1, ht.2.trans ha.le⟩
  have hTaylor := hasFTaylorSeriesUpToOn_trialReflectionProduct_strip hr hb hf
  rw [← hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (Nat.cast_le.mpr hj)
      (uniqueDiffOn_strip ((sub_lt_self a hr).trans ha)) hx',
    stripReflectionTaylor_left hj ht.2]
  rfl

/-- Within the joined strip, each reflected jet is bounded by the corresponding input
jet bound on the sampled strip, with a constant depending only on the orders. -/
theorem norm_iteratedFDerivWithin_trialReflectionProduct_strip_le {k j : ℕ} (hj : j ≤ k)
    {a b r M : ℝ} (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b))
    {x : ℝ × E} (hx : x ∈ trialReflectionStrip E (a - r) a)
    (hM : ∀ y ∈ trialReflectionStrip E a (a + ((k : ℝ) + 1) * r),
      ‖iteratedFDerivWithin ℝ j f (trialReflectionStrip E a b) y‖ ≤ M) :
    ‖iteratedFDerivWithin ℝ j (trialReflectionProduct k a f)
      (trialReflectionStrip E (a - r) b) x‖ ≤ trialReflectionJetConstant k j * M := by
  rw [iteratedFDerivWithin_trialReflectionProduct_strip_left hj hr hb hf hx]
  exact norm_reflected_jet_sum_le _ fun i ↦
    hM _ (mem_trialReflectionStrip.mpr (trialReflectionTime_mem_Icc i (mem_trialReflectionStrip.mp hx)))

/-- The joined strip jet on the original side agrees with the interior data jet,
including the seam and the upper endpoint of the input strip. -/
theorem iteratedFDerivWithin_trialReflectionProduct_strip_right {k j : ℕ} (hj : j ≤ k)
    {a b r : ℝ} (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b))
    {x : ℝ × E} (hx : x ∈ trialReflectionStrip E a b) :
    iteratedFDerivWithin ℝ j (trialReflectionProduct k a f) (trialReflectionStrip E (a - r) b) x =
      iteratedFDerivWithin ℝ j f (trialReflectionStrip E a b) x := by
  have ha := strip_right_endpoint_lt hr hb
  have ht := mem_trialReflectionStrip.mp hx
  have hx' : x ∈ trialReflectionStrip E (a - r) b :=
    mem_trialReflectionStrip.mpr ⟨(sub_le_self a hr.le).trans ht.1, ht.2⟩
  have hTaylor := hasFTaylorSeriesUpToOn_trialReflectionProduct_strip hr hb hf
  rw [← hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (Nat.cast_le.mpr hj)
      (uniqueDiffOn_strip ((sub_lt_self a hr).trans ha)) hx',
    stripReflectionTaylor_right ht.1]

/-- The extension is `C^k` in an ambient neighborhood of every point in the open
joined strip, in particular along the reflection seam. -/
theorem contDiffAt_trialReflectionProduct_strip {k : ℕ} {a b r : ℝ}
    (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b))
    {x : ℝ × E} (hx : x.1 ∈ Ioo (a - r) b) :
    ContDiffAt ℝ k (trialReflectionProduct k a f) x := by
  have hn : trialReflectionStrip E (a - r) b ∈ 𝓝 x :=
    Filter.mem_of_superset
      (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx))
      (fun _ hy ↦ mem_trialReflectionStrip.mpr (Ioo_subset_Icc_self hy))
  exact (contDiffOn_trialReflectionProduct_strip hr hb hf x
    (mem_trialReflectionStrip.mpr (Ioo_subset_Icc_self hx))).contDiffAt hn

/-- The finite-strip estimate controls ordinary jets on the reflected side at all
points strictly inside the joined strip. -/
theorem norm_iteratedFDeriv_trialReflectionProduct_local_strip_le {k j : ℕ} (hj : j ≤ k)
    {a b r M : ℝ} (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b))
    {x : ℝ × E} (hx : x.1 ∈ Ioc (a - r) a)
    (hM : ∀ y ∈ trialReflectionStrip E a (a + ((k : ℝ) + 1) * r),
      ‖iteratedFDerivWithin ℝ j f (trialReflectionStrip E a b) y‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (trialReflectionProduct k a f) x‖ ≤ trialReflectionJetConstant k j * M := by
  have ha := strip_right_endpoint_lt hr hb
  have hd : ContDiffAt ℝ j (trialReflectionProduct k a f) x :=
    (contDiffAt_trialReflectionProduct_strip hr hb hf ⟨hx.1, hx.2.trans_lt ha⟩).of_le (Nat.cast_le.mpr hj)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv
    (uniqueDiffOn_strip ((sub_lt_self a hr).trans ha)) hd
    (mem_trialReflectionStrip.mpr ⟨hx.1.le, hx.2.trans ha.le⟩)]
  exact norm_iteratedFDerivWithin_trialReflectionProduct_strip_le hj hr hb hf
    (mem_trialReflectionStrip.mpr ⟨hx.1.le, hx.2⟩) hM

/-- A mixed component with normal slots in `s` on the reflected side is the weighted
sum of the corresponding input components, with one slope factor per normal slot. -/
theorem iteratedFDerivWithin_trialReflectionProduct_strip_mixed {k j : ℕ} (hj : j ≤ k)
    {a b r : ℝ} (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b))
    {x : ℝ × E} (hx : x ∈ trialReflectionStrip E (a - r) a)
    (s : Finset (Fin j)) (v : Fin j → ℝ × E)
    (hn : ∀ l ∈ s, (v l).2 = 0) (ht : ∀ l ∉ s, (v l).1 = 0) :
    iteratedFDerivWithin ℝ j (trialReflectionProduct k a f) (trialReflectionStrip E (a - r) b) x v =
      ∑ i : Fin (k + 1), (trialReflectionWeight i * trialReflectionNode i ^ s.card) •
        iteratedFDerivWithin ℝ j f (trialReflectionStrip E a b) (trialReflectionTime a i x.1, x.2) v := by
  classical
  rw [iteratedFDerivWithin_trialReflectionProduct_strip_left hj hr hb hf hx]
  simp only [sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hv : (fun l ↦ trialReflectionProdLinear E i (v l)) =
      s.piecewise (fun l ↦ trialReflectionNode i • v l) v := by
    funext l
    rw [trialReflectionProdLinear_apply]
    by_cases hl : l ∈ s
    · rw [Finset.piecewise, ite_eq_left hl]
      apply Prod.ext
      · rfl
      · simp only [Prod.smul_snd, hn l hl, smul_zero]
    · rw [Finset.piecewise, ite_eq_right hl]
      exact Prod.ext (by simp only [ht l hl, mul_zero]) rfl
  rw [hv, ContinuousMultilinearMap.map_piecewise_smul, Finset.prod_const, smul_smul]

/-- A uniform bound for a particular mixed component on the sampled strip controls
that same component after reflection, with a constant for the number of normal slots. -/
theorem norm_iteratedFDerivWithin_trialReflectionProduct_strip_mixed_le {k j : ℕ} (hj : j ≤ k)
    {a b r M : ℝ} (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b))
    {x : ℝ × E} (hx : x ∈ trialReflectionStrip E (a - r) a)
    (s : Finset (Fin j)) (v : Fin j → ℝ × E)
    (hn : ∀ l ∈ s, (v l).2 = 0) (ht : ∀ l ∉ s, (v l).1 = 0)
    (hM : ∀ y ∈ trialReflectionStrip E a (a + ((k : ℝ) + 1) * r),
      ‖iteratedFDerivWithin ℝ j f (trialReflectionStrip E a b) y v‖ ≤ M) :
    ‖iteratedFDerivWithin ℝ j (trialReflectionProduct k a f)
      (trialReflectionStrip E (a - r) b) x v‖ ≤ trialReflectionJetConstant k s.card * M := by
  rw [iteratedFDerivWithin_trialReflectionProduct_strip_mixed hj hr hb hf hx s v hn ht,
    trialReflectionJetConstant, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (hM _ (mem_trialReflectionStrip.mpr (trialReflectionTime_mem_Icc i (mem_trialReflectionStrip.mp hx))))
    (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))

end NLW
