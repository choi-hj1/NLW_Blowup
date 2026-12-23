module

public import NLW.Acoustic.OuterSlowWords
public import NLW.Angular.RoundSlowProjectedLifespan
import all NLW.Angular.RoundSlowActualWords
import all NLW.Angular.RoundSlowProjectedLifespan
import NLW.Angular.RoundSlowMixedRegularity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The word system of the slow solution

Lemma 4.7 (Section 4.5). Assume that polynomial trials of the slow equation converge uniformly, with
all retained rotation words, to the rotation words of the limit (`hconv`), and that the limit
satisfies the zeroth-order velocity equation (`hpde`). Then the spatial derivatives of the words of
the limit are given by the next words, and the words of higher order satisfy the time rates of the
system. This is the input of the joint regularity theorem.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

/-- The spatial derivative of a word of a uniform limit of polynomial trials. -/
theorem hasFDerivAt_outerSlow_word_of_trials {J : ℝ} (hJ : 0 < J) {N : ℕ}
    {φ : ℕ → ℕ} {z : (n : ℕ) → roundPolynomialTrial n} {W : UnitSphere → ℝ}
    (hconv : ∀ w : Word, w.length ≤ N →
      TendstoUniformly (fun n (y : UnitSphere) => roundPolynomialTrialWord (φ n) J w (z (φ n)) y)
        (scaledSphereWord J w W) atTop)
    {w : Word} (hw : w.length < N) {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (fun x => scaledSphereWord J w W (sphereNormalize x)) (∑ ij : Fin 3 × Fin 3,
      scaledSphereWord J (ij :: w) W (sphereNormalize x) • normalizedHeatSpaceCoefficient J ij x) x := by
  have hc (ij : Fin 3 × Fin 3) : ContinuousAt (normalizedHeatSpaceCoefficient J ij) x := by
    have h := (contDiffOn_outerSlow_coefficient J ij univ univ).continuousOn.continuousAt
      (x := ((0 : ℝ), x)) ((isOpen_univ.prod (isOpen_outerSlowCone isOpen_univ)).mem_nhds
        ⟨mem_univ _, hx, mem_univ _⟩)
    exact h.comp (f := fun y : Space => ((0 : ℝ), y)) (continuousAt_const.prodMk continuousAt_id)
  let B : ℝ := ∑ ij : Fin 3 × Fin 3, (‖normalizedHeatSpaceCoefficient J ij x‖ + 1)
  have hB : 0 < B := Finset.sum_pos (fun ij _ => by positivity) Finset.univ_nonempty
  have hnear : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧
      ∀ ij, ‖normalizedHeatSpaceCoefficient J ij y‖ ≤ ‖normalizedHeatSpaceCoefficient J ij x‖ + 1 :=
    (eventually_ne_nhds hx).and (eventually_all.mpr fun ij =>
      ((hc ij).norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le)
  obtain ⟨O, hO, hOopen, hxO⟩ := eventually_nhds_iff.mp hnear
  let F (n : ℕ) (y : Space) := roundPolynomialTrialWord (φ n) J w (z (φ n)) (sphereNormalize y)
  let F' (n : ℕ) (y : Space) := ∑ ij : Fin 3 × Fin 3,
    roundPolynomialTrialWord (φ n) J (ij :: w) (z (φ n)) (sphereNormalize y) •
      normalizedHeatSpaceCoefficient J ij y
  let L (y : Space) := ∑ ij : Fin 3 × Fin 3,
    scaledSphereWord J (ij :: w) W (sphereNormalize y) • normalizedHeatSpaceCoefficient J ij y
  have hF (n : ℕ) (y : Space) (hy : y ∈ O) : HasFDerivAt (F n) (F' n y) y := by
    have hs := contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift (φ n) (z (φ n))).property
    have h := hasFDerivAt_normalizedSphereWord_space (t := 0)
      (u := fun _ (y : UnitSphere) => (roundPolynomialTrialLift (φ n) (z (φ n)) : Space → ℝ) y)
      hJ hs (fun _ => rfl) w (hO y hy).1
    refine (h.congr_fderiv (Finset.sum_congr rfl fun ij _ => ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => ?_)
    · simp only [normalizedSphereWord, scaledSphereWord_restrict J _ hs,
        roundPolynomialTrialWord_apply]
    · simp only [normalizedSphereWord, scaledSphereWord_restrict J _ hs, F,
        roundPolynomialTrialWord_apply]
  have hF' : TendstoUniformlyOn F' L atTop O := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have h : ∀ᶠ n in atTop, ∀ ij : Fin 3 × Fin 3, ∀ y : UnitSphere,
        dist (scaledSphereWord J (ij :: w) W y)
          (roundPolynomialTrialWord (φ n) J (ij :: w) (z (φ n)) y) < η / (2 * B) :=
      eventually_all.mpr fun ij => Metric.tendstoUniformly_iff.mp
        (hconv (ij :: w) (by simp only [List.length_cons]; omega)) _ (by positivity)
    filter_upwards [h] with n hn y hy
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ ij : Fin 3 × Fin 3, η / (2 * B) * (‖normalizedHeatSpaceCoefficient J ij x‖ + 1) := by
        apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
        refine ((congrArg norm (sub_smul _ _ _)).symm.trans (norm_smul _ _)).le.trans ?_
        exact mul_le_mul (hn ij (sphereNormalize y)).le ((hO y hy).2 ij) (norm_nonneg _)
          (by positivity)
      _ = η / 2 := by
        rw [← Finset.mul_sum]
        change η / (2 * B) * B = η / 2
        field_simp
      _ < η := half_lt_self hη
  exact hasFDerivAt_of_tendstoUniformlyOn hOopen hF' (fun n y hy => hF n y hy)
    (fun y _ => (hconv w hw.le).tendsto_at (sphereNormalize y)) hxO

/-- The rotation words of a limit of polynomial trials form a word system on every
open part `D` of the sphere. Assumed: the trials solve the trial equations on
`[a, b]`, `hconv` (uniform convergence to the rotation words of `W` and `G`
through order `K`), the lower bounds `hpos`, and the zeroth-order velocity
equation `hpde` on `D`. -/
theorem outerSlowWordSystem_of_trials {a b J ε c₀ e : ℝ} {K : ℕ} (hJ : 0 < J)
    (ha : 0 < a) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {S : Space → ℝ} (hS : ContDiff ℝ ∞ S)
    {D : Set UnitSphere} (hD : IsOpen D)
    {z : (n : ℕ) → ℝ → roundPolynomialTrial n × roundPolynomialTrial n}
    {φ : ℕ → ℕ} {W G : ℝ → C(UnitSphere, ℝ)}
    (hz : ∀ n, IsIntervalODESolution (roundSlowTrialField n J (ε ^ 2 * c₀) r
      (fun _ => ⟨fun x => S x, hS.continuous.comp continuous_subtypeVal⟩)) (z n) a b)
    (hconv : ∀ w : Word, w.length ≤ K →
      TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
        roundPolynomialTrialWord (φ n) J w (z (φ n) q.1).1 q.2)
        (fun q => scaledSphereWord J w (W q.1) q.2) atTop ∧
      TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
        roundPolynomialTrialWord (φ n) J w (z (φ n) q.1).2 q.2)
        (fun q => scaledSphereWord J w (G q.1) q.2) atTop)
    (hpos : ∀ t ∈ Icc a b, ∀ x : UnitSphere, 1 / 2 ≤ r t + W t x ∧
      t / 2 ≤ outgoingSlowA ε c₀ t (r t + W t x))
    (hpde : ∀ t ∈ Icc a b, ∀ x ∈ D,
      HasDerivWithinAt (fun s => r s + W s x)
        ((S x + e - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
          outgoingSlowA ε c₀ t (r t + W t x)) (Icc a b) t) :
    OuterSlowWordSystem a b J (ε ^ 2 * c₀) e K D r (fun w y => scaledAngularWord J w S (y : Space))
      (fun w t => scaledSphereWord J w (W t)) (fun w t => scaledSphereWord J w (G t)) := by
  have hzc n := HasDerivWithinAt.continuousOn (hz n)
  let wF := actualSlowFamilyOfTrial hJ.ne' (fun n => (hzc n).fst) (fun w hw => (hconv w hw).1)
  let gF := actualSlowFamilyOfTrial hJ.ne' (fun n => (hzc n).snd) (fun w hw => (hconv w hw).2)
  have hcont {M : ℕ} (f : ActualSlowWordFamily a b J M) (w : SlowRotationWord) (hw : w.length ≤ M) :
      ContinuousOn (fun q : ℝ × UnitSphere => f.val w q.1 q.2)
        (Icc a b ×ˢ (univ : Set UnitSphere)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hmap : Continuous (fun q : ↥(Icc a b ×ˢ (univ : Set UnitSphere)) =>
        ((⟨q.1.1, q.2.1⟩ : Icc a b), q.1.2)) :=
      (continuous_subtypeVal.fst.subtype_mk (fun q => q.2.1)).prodMk continuous_subtypeVal.snd
    exact (f.continuous w hw).comp hmap
  have hslice (t : Icc a b) {f : (n : ℕ) → ℝ → roundPolynomialTrial n} {U : ℝ → UnitSphere → ℝ}
      {w : Word} (h : TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
        roundPolynomialTrialWord (φ n) J w (f (φ n) q.1) q.2)
        (fun q => scaledSphereWord J w (U q.1) q.2) atTop) :
      TendstoUniformly (fun n (y : UnitSphere) => roundPolynomialTrialWord (φ n) J w (f (φ n) t) y)
        (scaledSphereWord J w (U t)) atTop :=
    h.comp (fun y : UnitSphere => (t, y))
  have hV0 (t : ℝ) (y : UnitSphere) :
      outerSlowVelocityWord r (fun w t => scaledSphereWord J w (W t)) [] t y = r t + W t y := rfl
  have hM0 (t : ℝ) (y : UnitSphere) :
      outerSlowMassWord (ε ^ 2 * c₀) r (fun w t => scaledSphereWord J w (W t)) [] t y =
        outgoingSlowA ε c₀ t (r t + W t y) := by
    rw [outerSlowMassWord, roundSlowSpatialQuotient_eq]
    simp only [slowWordProductRemainder, List.map_nil, List.sum_nil, sub_zero, List.isEmpty_nil,
      ite_true, hV0]
    unfold outgoingSlowA
    ring
  refine ⟨fun w hw => (hcont wF w hw).mono (prod_mono le_rfl (subset_univ _)),
    fun w hw => (hcont gF w hw).mono (prod_mono le_rfl (subset_univ _)),
    fun w hw t ht x hx => hasFDerivAt_outerSlow_word_of_trials hJ (φ := φ)
      (z := fun n => (z n t).1) (fun v hv => hslice ⟨t, ht⟩ (f := fun n s => (z n s).1)
        (U := fun s => W s) (hconv v hv).1) hw hx.1,
    fun w hw t ht x hx => hasFDerivAt_outerSlow_word_of_trials hJ (φ := φ)
      (z := fun n => (z n t).2) (fun v hv => hslice ⟨t, ht⟩ (f := fun n s => (z n s).2)
        (U := fun s => G s) (hconv v hv).2) hw hx.1,
    fun w _ x hx => (contDiffAt_comp_sphereNormalize (contDiff_scaledAngularWord J w hS)
      hx.1).contDiffWithinAt, ?_, ?_,
    fun w hw t ht y _ => hasDerivWithinAt_roundSlow_potential_word_of_trials hz w (hconv w hw).1
      (hconv w hw).2 ht y, ?_⟩
  · intro t ht y _
    rw [hV0]
    exact ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hpos t ht y).1).ne'
  · intro t ht y _
    rw [hM0]
    exact ((half_pos (ha.trans_le ht.1)).trans_le (hpos t ht y).2).ne'
  · intro w hw t ht x hx
    let N := K - 2
    have hN : w.length ≤ N := by omega
    have hNK : N ≤ K := by omega
    let vF := (ActualSlowWordFamily.scalar (a := a) (b := b) (J := J) N r
      hr.continuous.continuousOn).add (wF.restrict hNK)
    have hvpos (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) : vF.val [] t x ≠ 0 :=
      ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hpos t ht x).1)
    let oneF := ActualSlowWordFamily.scalar (a := a) (b := b) (J := J) N (fun _ => 1)
      continuousOn_const
    let invF := vF.quot oneF hvpos
    let affF := ActualSlowWordFamily.scalar (a := a) (b := b) (J := J) N
      (fun t => t - 1 - ε ^ 2 * c₀) ((continuous_id.sub continuous_const).sub
        continuous_const).continuousOn
    let massF := invF.add affF
    have hmasspos (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) : massF.val [] t x ≠ 0 := by
      change outerSlowMassWord (ε ^ 2 * c₀) r (fun w t => scaledSphereWord J w (W t)) [] t x ≠ 0
      rw [hM0]
      exact ((half_pos (ha.trans_le ht.1)).trans_le (hpos t ht x).2).ne'
    let lapF := ActualSlowWordFamily.finsetSum (Finset.univ : Finset (Fin 3 × Fin 3)) (fun ij =>
      gF.append (M := N) [ij, ij] (by simp only [List.length_cons, List.length_nil]; omega))
    let sF := (actualSlowFamilyOfSource (a := a) (b := b) hJ.ne' N hS).add
      (ActualSlowWordFamily.scalar N (fun _ => e) continuousOn_const)
    let forceF := sF.add (lapF.constMul (-(1 / 4)))
    let qF := massF.quot forceF hmasspos
    have hq0 (t : ℝ) (x : UnitSphere) : qF.val [] t x =
        (S x + e - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
          outgoingSlowA ε c₀ t (r t + W t x) := by
      rw [ActualSlowWordFamily.quot_nil]
      congr 1
      · change S x + e + -(1 / 4 : ℝ) *
          (∑ ij : Fin 3 × Fin 3, scaledSphereWord J [ij, ij] (G t) x) = _
        have h := congrFun (inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord J (G t)) x
        change (J ^ 2)⁻¹ * sphereLaplacian (G t) x = _ at h
        rw [show (J ^ 2)⁻¹ / 2 * sphereLaplacian (G t) x =
          (1 / 2 : ℝ) * ((J ^ 2)⁻¹ * sphereLaplacian (G t) x) by ring, h]
        ring
      · exact hM0 t x
    have hint (u v : ℝ) (y : UnitSphere) (hsub : ∀ s ∈ uIcc u v, (s, y) ∈ Icc a b ×ˢ D) :
        vF.val [] v y - vF.val [] u y = ∫ s in u..v, qF.val [] s y := by
      have hy : y ∈ D := (hsub u left_mem_uIcc).2
      have hsub' : uIcc u v ⊆ Icc a b := fun s hs => (hsub s hs).1
      have hc : ContinuousOn (fun s => qF.val [] s y) (Icc a b) :=
        (hcont qF [] (Nat.zero_le _)).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨hs, mem_univ _⟩)
      have hd (s : ℝ) (hs : s ∈ Icc a b) :
          HasDerivWithinAt (fun s => vF.val [] s y) (qF.val [] s y) (Icc a b) s :=
        (hpde s hs y hy).congr_deriv (hq0 s y).symm
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (fun s hs => (hd s (hsub' hs)).continuousWithinAt.mono hsub') (fun s hs => ?_)
        ((hc.mono hsub').intervalIntegrable)
      have hl : a ≤ min u v := (hsub' (show min u v ∈ uIcc u v from ⟨le_rfl, min_le_max⟩)).1
      have hr' : max u v ≤ b := (hsub' (show max u v ∈ uIcc u v from ⟨min_le_max, le_rfl⟩)).2
      exact ((hd s (hsub' ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
        (Icc_mem_nhds (hl.trans_lt hs.1) (hs.2.trans_le hr'))).hasDerivWithinAt
    have hΩ : Icc a b ×ˢ D ∈ 𝓝[Icc a b ×ˢ (univ : Set UnitSphere)] (t, x) :=
      mem_nhdsWithin_prod_iff.mpr ⟨Icc a b, self_mem_nhdsWithin, D,
        mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hx), Subset.rfl⟩
    have hQcont (u : SlowRotationWord) (hu : u.length ≤ N) :
        ContinuousOn (fun q : ℝ × UnitSphere => scaledSphereWord J u (qF.val [] q.1) q.2)
          (Icc a b ×ˢ D) :=
      ((hcont qF u hu).mono (prod_mono le_rfl (subset_univ _))).congr (fun q hq =>
        congrFun (qF.eq_word hJ.ne' u hu hq.1) q.2)
    have hrot (u : SlowRotationWord) (hu : u.length < N) :
        ∀ s y, (s, y) ∈ Icc a b ×ˢ D → ∀ i j (hij : i ≠ j),
        DifferentiableAt ℝ
          (fun l => scaledSphereWord J u (vF.val [] s) (sphereMap (rotPlane i j hij l) y)) 0 ∧
        DifferentiableAt ℝ
          (fun l => scaledSphereWord J u (qF.val [] s) (sphereMap (rotPlane i j hij l) y)) 0 := by
      intro s y hs i j hij
      rw [vF.eq_word hJ.ne' u hu.le hs.1, qF.eq_word hJ.ne' u hu.le hs.1]
      exact ⟨by simpa only [actualSlowRotation, dite_eq_left hij] using
        (vF.rotation u hu s hs.1 (i, j) y).differentiableAt,
        by simpa only [actualSlowRotation, dite_eq_left hij] using
        (qF.rotation u hu s hs.1 (i, j) y).differentiableAt⟩
    have h := hasDerivWithinAt_scaledSphereWord_of_local_integral ht hΩ hQcont hrot hint w hN
    rw [qF.eq_word hJ.ne' w hN ht] at h
    exact h.congr_of_mem (fun s hs => congrFun (vF.eq_word hJ.ne' w hN hs).symm x) ht

/-- The rotation words of a smooth function plus a constant plus a limit of
trials are the sums of the words. -/
theorem scaledSphereWord_outerSlow_add_of_trials {a b J : ℝ} {K : ℕ} (hJ : 0 < J)
    {z : (n : ℕ) → ℝ → roundPolynomialTrial n} {φ : ℕ → ℕ} {W : ℝ → C(UnitSphere, ℝ)}
    (hz : ∀ n, ContinuousOn (z n) (Icc a b))
    (hconv : ∀ w : Word, w.length ≤ K →
      TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
        roundPolynomialTrialWord (φ n) J w (z (φ n) q.1) q.2)
        (fun q => scaledSphereWord J w (W q.1) q.2) atTop)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) {w : Word} (hw : w.length ≤ K)
    {t : ℝ} (ht : t ∈ Icc a b) (y : UnitSphere) :
    scaledSphereWord J w (fun x : UnitSphere => f x + c + W t x) y =
      scaledAngularWord J w f (y : Space) + (if w.isEmpty then c else 0) +
        scaledSphereWord J w (W t) y := by
  let F := ((actualSlowFamilyOfSource (a := a) (b := b) hJ.ne' K hf).add
    (ActualSlowWordFamily.scalar K (fun _ => c) continuousOn_const)).add
      (actualSlowFamilyOfTrial hJ.ne' hz hconv)
  exact congrFun (F.eq_word hJ.ne' w hw ht) y

/-- The rotation words of the time coefficient of a limit of trials are the
quotient words. -/
theorem scaledSphereWord_outerSlow_mass_of_trials {a b J ε c₀ : ℝ} {K : ℕ} (hJ : 0 < J)
    {z : (n : ℕ) → ℝ → roundPolynomialTrial n} {φ : ℕ → ℕ} {W : ℝ → C(UnitSphere, ℝ)}
    (hz : ∀ n, ContinuousOn (z n) (Icc a b))
    (hconv : ∀ w : Word, w.length ≤ K →
      TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
        roundPolynomialTrialWord (φ n) J w (z (φ n) q.1) q.2)
        (fun q => scaledSphereWord J w (W q.1) q.2) atTop)
    {r : ℝ → ℝ} (hr : Continuous r) (hpos : ∀ t ∈ Icc a b, ∀ x : UnitSphere, r t + W t x ≠ 0)
    {w : Word} (hw : w.length ≤ K) {t : ℝ} (ht : t ∈ Icc a b) (y : UnitSphere) :
    scaledSphereWord J w (fun x : UnitSphere => outgoingSlowA ε c₀ t (r t + W t x)) y =
      outerSlowMassWord (ε ^ 2 * c₀) r (fun w t => scaledSphereWord J w (W t)) w t y := by
  let vF := (ActualSlowWordFamily.scalar (a := a) (b := b) (J := J) K r hr.continuousOn).add
    (actualSlowFamilyOfTrial hJ.ne' hz hconv)
  let massF := (vF.quot (ActualSlowWordFamily.scalar (a := a) (b := b) (J := J) K (fun _ => 1)
    continuousOn_const) hpos).add (ActualSlowWordFamily.scalar (a := a) (b := b) (J := J) K
      (fun t => t - 1 - ε ^ 2 * c₀) ((continuous_id.sub continuous_const).sub
        continuous_const).continuousOn)
  have h := congrFun (massF.eq_word hJ.ne' w hw ht) y
  have h₀ : massF.val [] t = fun x => outgoingSlowA ε c₀ t (r t + W t x) := by
    funext x
    change outerSlowMassWord (ε ^ 2 * c₀) r (fun w t => scaledSphereWord J w (W t)) [] t x = _
    rw [outerSlowMassWord, roundSlowSpatialQuotient_eq]
    simp only [slowWordProductRemainder, List.map_nil, List.sum_nil, sub_zero, List.isEmpty_nil,
      ite_true]
    change 1 / (r t + W t x) + (t - 1 - ε ^ 2 * c₀) = _
    unfold outgoingSlowA
    ring
  rw [h₀] at h
  exact h

end NLW
