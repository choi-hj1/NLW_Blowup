module

public import NLW.Scalar.WeylEvaluatedPositivity
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

public import Mathlib.Analysis.Normed.Group.Submodule

import NLW.Scalar.FourierField
import Mathlib.Logic.Equiv.List
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Polynomial test spaces for compactified Weyl pairings -/

public section

namespace NLW

open Set Filter MeasureTheory FourierTransform
open scoped ContDiff Topology InnerProductSpace ComplexConjugate SchwartzMap

section PolynomialJets

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate a polynomial in ambient linear coordinates. -/
@[expose] noncomputable def ambientPolynomial (a : ι → E →L[ℝ] ℝ) :
    MvPolynomial ι ℝ →ₐ[ℝ] (E → ℝ) :=
  MvPolynomial.aeval (fun i x ↦ a i x)

/-- Ambient coordinate polynomials are smooth before restriction to any compact set. -/
theorem contDiff_ambientPolynomial (a : ι → E →L[ℝ] ℝ) (p : MvPolynomial ι ℝ) :
    ContDiff ℝ ∞ (ambientPolynomial a p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [ambientPolynomial, MvPolynomial.aeval_C]
    exact contDiff_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    exact hp.mul (by simpa [ambientPolynomial] using (a i).contDiff (n := ∞))

/-- Record ambient derivatives through order `m` as continuous functions on `S`. -/
@[expose] noncomputable def polynomialJet (a : ι → E →L[ℝ] ℝ) (S : Set E) (m : ℕ) :
    MvPolynomial ι ℝ →ₗ[ℝ]
      ((j : Fin (m + 1)) → C(S, E [×j.val]→L[ℝ] ℝ)) where
  toFun p j :=
    ⟨fun x ↦ iteratedFDeriv ℝ j.val (ambientPolynomial a p) x,
      ((contDiff_ambientPolynomial a p).continuous_iteratedFDeriv (by simp)).comp
        continuous_subtypeVal⟩
  map_add' p q := by
    ext j x v
    change iteratedFDeriv ℝ j.val (ambientPolynomial a (p + q)) x v = _
    rw [map_add, iteratedFDeriv_add_apply
      ((contDiff_ambientPolynomial a p).contDiffAt.of_le (by simp))
      ((contDiff_ambientPolynomial a q).contDiffAt.of_le (by simp))]
    rfl
  map_smul' r p := by
    ext j x v
    change iteratedFDeriv ℝ j.val (ambientPolynomial a (r • p)) x v = _
    rw [map_smul, iteratedFDeriv_const_smul_apply
      ((contDiff_ambientPolynomial a p).contDiffAt.of_le (by simp))]
    rfl

/-- The space of polynomial jets, with the maximum of the ambient derivative
supremum norms when the enclosing set is compact. -/
noncomputable abbrev PolynomialJetSpace (a : ι → E →L[ℝ] ℝ) (S : Set E) (m : ℕ) :=
  LinearMap.range (polynomialJet a S m)

/-- The jet of an ambient polynomial as a member of the normed test space. -/
@[expose] noncomputable def toPolynomialJet (a : ι → E →L[ℝ] ℝ) (S : Set E) (m : ℕ) :
    MvPolynomial ι ℝ →ₗ[ℝ] PolynomialJetSpace a S m :=
  (polynomialJet a S m).rangeRestrict

/-- Choose an ambient polynomial representing the compact jet. -/
noncomputable def polynomialJetRepresentative
    (a : ι → E →L[ℝ] ℝ) (S : Set E) (m : ℕ) (v : PolynomialJetSpace a S m) :
    MvPolynomial ι ℝ :=
  ((polynomialJet a S m).surjective_rangeRestrict v).choose

/-- The representative recovers every component of the compact jet. -/
theorem toPolynomialJet_representative
    (a : ι → E →L[ℝ] ℝ) (S : Set E) (m : ℕ) (v : PolynomialJetSpace a S m) :
    toPolynomialJet a S m (polynomialJetRepresentative a S m v) = v :=
  ((polynomialJet a S m).surjective_rangeRestrict v).choose_spec

/-- The norm of a test controls each derivative at every point of the enclosing set. -/
theorem norm_iteratedFDeriv_polynomialJetRepresentative_le
    (a : ι → E →L[ℝ] ℝ) {S : Set E} [CompactSpace S] {m j : ℕ}
    (v : PolynomialJetSpace a S m) (hj : j ≤ m) (x : S) :
    ‖iteratedFDeriv ℝ j (ambientPolynomial a (polynomialJetRepresentative a S m v)) x‖ ≤
      ‖v‖ := by
  let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have h := congrArg (fun w : PolynomialJetSpace a S m ↦ w.val k x)
    (toPolynomialJet_representative a S m v)
  change iteratedFDeriv ℝ j (ambientPolynomial a (polynomialJetRepresentative a S m v)) x =
    v.val k x at h
  rw [h]
  exact (ContinuousMap.norm_coe_le_norm (v.val k) x).trans (norm_le_pi_norm v.val k)

/-- Continuous restriction of compact jets to any compact subset of the enclosing set. -/
noncomputable def polynomialJetRestriction
    (a : ι → E →L[ℝ] ℝ) {S X : Set E} [CompactSpace S] [CompactSpace X]
    (hXS : X ⊆ S) (m : ℕ) : PolynomialJetSpace a S m →L[ℝ] C(X, ℝ) := by
  let F : PolynomialJetSpace a S m →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun v ↦
        ⟨fun x ↦ v.val 0 ⟨x, hXS x.property⟩ (fun i ↦ Fin.elim0 i),
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) ℝ
            (fun i ↦ Fin.elim0 i)).continuous.comp
            ((v.val 0).continuous.comp (continuous_subtypeVal.subtype_mk _))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact F.mkContinuous 1 fun v ↦
    (ContinuousMap.norm_le (F v) (mul_nonneg zero_le_one (norm_nonneg v) : 0 ≤ 1 * ‖v‖)).2 fun x ↦ by
      rw [one_mul]
      change ‖v.val 0 ⟨x, hXS x.property⟩ (fun i ↦ Fin.elim0 i)‖ ≤ ‖v‖
      have h (g : E [×0]→L[ℝ] ℝ) : ‖g (fun i ↦ Fin.elim0 i)‖ ≤ ‖g‖ := by
        have h₀ := g.le_opNorm (fun i ↦ Fin.elim0 i)
        simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h₀
      exact (h (v.val 0 ⟨x, hXS x.property⟩)).trans ((ContinuousMap.norm_coe_le_norm (v.val 0) ⟨x, hXS x.property⟩).trans
        (norm_le_pi_norm v.val 0))

/-- At a point of the compact test set the chosen ambient representative
evaluates to the continuous restriction. -/
theorem polynomialJetRestriction_apply
    (a : ι → E →L[ℝ] ℝ) {S X : Set E} [CompactSpace S] [CompactSpace X]
    (hXS : X ⊆ S) (m : ℕ) (v : PolynomialJetSpace a S m) (x : X) :
    polynomialJetRestriction a hXS m v x =
      ambientPolynomial a (polynomialJetRepresentative a S m v) x := by
  have h := congrArg (fun w : PolynomialJetSpace a S m ↦
      w.val 0 ⟨x, hXS x.property⟩ (fun i ↦ Fin.elim0 i))
    (toPolynomialJet_representative a S m v)
  exact h.symm

/-- Restricting a polynomial jet evaluates its zeroth derivative on the test set. -/
theorem polynomialJetRestriction_toPolynomialJet_apply
    (a : ι → E →L[ℝ] ℝ) {S X : Set E} [CompactSpace S] [CompactSpace X]
    (hXS : X ⊆ S) (m : ℕ) (p : MvPolynomial ι ℝ) (x : X) :
    polynomialJetRestriction a hXS m (toPolynomialJet a S m p) x =
      ambientPolynomial a p x := by
  rfl

/-- Coordinate polynomials restrict densely to a compact set on which the
coordinates separate points. -/
theorem denseRange_polynomialJetRestriction
    (a : ι → E →L[ℝ] ℝ) {S X : Set E} [CompactSpace S] [CompactSpace X]
    (hXS : X ⊆ S) (m : ℕ) (ha : Function.Injective (fun x : X ↦ fun i ↦ a i x)) :
    DenseRange (polynomialJetRestriction a hXS m) := by
  let eval : MvPolynomial ι ℝ →ₐ[ℝ] C(X, ℝ) :=
    MvPolynomial.aeval (fun i ↦ ⟨fun x ↦ a i x, (a i).continuous.comp continuous_subtypeVal⟩)
  have heval (p : MvPolynomial ι ℝ) (x : X) : eval p x = ambientPolynomial a p x := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [eval, ambientPolynomial]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp, eval, ambientPolynomial]
  have hsep : eval.range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, a i x ≠ a i y := by
      by_contra! h
      exact hxy (ha (funext h))
    exact ⟨_, ⟨eval (MvPolynomial.X i), ⟨_, rfl⟩, rfl⟩, by simpa [eval] using hi⟩
  have hclosure := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    eval.range hsep
  intro g
  apply closure_mono _ (show g ∈ closure (eval.range : Set C(X, ℝ)) by
    change g ∈ eval.range.topologicalClosure
    rw [hclosure]
    trivial)
  rintro _ ⟨p, rfl⟩
  exact ⟨toPolynomialJet a S m p, ContinuousMap.ext fun x ↦
    (polynomialJetRestriction_toPolynomialJet_apply a hXS m p x).trans (heval p x).symm⟩

/-- Polynomials with rational coefficients are dense in the compact ambient jet norm. -/
theorem denseRange_rationalPolynomialJet
    (a : ι → E →L[ℝ] ℝ) (S : Set E) [CompactSpace S] (m : ℕ) :
    DenseRange (fun p : MvPolynomial ι ℚ ↦
      toPolynomialJet a S m (MvPolynomial.map (Rat.castHom ℝ) p)) := by
  let F := toPolynomialJet a S m
  let G := MvPolynomial.map (Rat.castHom ℝ) (σ := ι)
  intro v
  obtain ⟨p, rfl⟩ := (polynomialJet a S m).surjective_rangeRestrict v
  change F p ∈ closure (range (F ∘ G))
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    let f (t : ℝ) := t • F (MvPolynomial.monomial e 1)
    have hf : Continuous f := continuous_id.smul continuous_const
    have hr := mem_closure_image hf.continuousAt
      (Rat.denseRange_cast (𝕜 := ℝ) r)
    have heq (t : ℝ) : f t = F (MvPolynomial.monomial e t) := by
      change t • F (MvPolynomial.monomial e 1) = _
      rw [← map_smul]
      simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hsub : f '' range (fun q : ℚ ↦ (q : ℝ)) ⊆ range (F ∘ G) := by
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨MvPolynomial.monomial e q, ?_⟩
      change F (MvPolynomial.map (Rat.castHom ℝ) (MvPolynomial.monomial e q)) = _
      rw [MvPolynomial.map_monomial]
      exact (heq q).symm
    rw [← heq r]
    exact closure_mono hsub hr
  | add p q hp hq =>
    rw [map_add]
    exact map_mem_closure₂ (f := fun v w : PolynomialJetSpace a S m ↦ v + w)
      (((continuous_subtypeVal.comp continuous_fst).add
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _) hp hq (by
      rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
      exact ⟨b + c, by simp only [Function.comp_apply, map_add]⟩)

/-- Countably many rational polynomials suffice for separability in the jet norm. -/
instance instSeparablePolynomialJetSpace [Countable ι]
    (a : ι → E →L[ℝ] ℝ) (S : Set E) [CompactSpace S] (m : ℕ) :
    TopologicalSpace.SeparableSpace (PolynomialJetSpace a S m) := by
  let : Countable (ι →₀ ℕ) := (Finsupp.graph_injective ι ℕ).countable
  let : Countable ((ι →₀ ℕ) →₀ ℚ) := (Finsupp.graph_injective (ι →₀ ℕ) ℚ).countable
  let : Countable (MvPolynomial ι ℚ) := AddMonoidAlgebra.coeff_injective.countable
  exact (denseRange_rationalPolynomialJet a S m).separableSpace'

/-- The constant polynomial supplies the unit test. -/
theorem polynomialJetRestriction_one
    (a : ι → E →L[ℝ] ℝ) {S X : Set E} [CompactSpace S] [CompactSpace X]
    (hXS : X ⊆ S) (m : ℕ) :
    polynomialJetRestriction a hXS m (toPolynomialJet a S m 1) = 1 := by
  ext x
  rw [polynomialJetRestriction_toPolynomialJet_apply, map_one]
  rfl

private theorem norm_iteratedFDeriv_comp_of_contDiffAt
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → E} {g : E → G} {x : F} {n : ℕ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiff ℝ ∞ g) {C D : ℝ}
    (hC : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (hD : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ D ^ j) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨V, hV, hfV⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hUV, hU, hx⟩ := mem_nhds_iff.mp hV
  have h := norm_iteratedFDerivWithin_comp_le
    (hg.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffOn (hfV.mono hUV) le_rfl
    uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ f U) hx (D := D)
    (fun j hj ↦ by simpa only [iteratedFDerivWithin_univ] using hC j hj)
    (fun j hj hj' ↦ by
      rw [iteratedFDerivWithin_of_isOpen j hU hx]
      exact hD j hj hj')
  rwa [iteratedFDerivWithin_of_isOpen n hU hx] at h

private theorem norm_iteratedFDeriv_mul_of_contDiffAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → ℂ} {x : F} {n : ℕ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y * g y) x‖ ≤
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ *
        ‖iteratedFDeriv ℝ (n - j) g x‖ := by
  obtain ⟨V, hV, hfV⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨W, hW, hgW⟩ := hg.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hUsub, hU, hx⟩ := mem_nhds_iff.mp (inter_mem hV hW)
  have h := norm_iteratedFDerivWithin_mul_le
    (hfV.mono (hUsub.trans inter_subset_left)) (hgW.mono (hUsub.trans inter_subset_right))
    hU.uniqueDiffOn hx le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hx] using h

/-- Smooth evaluation on compact parameter sets transfers the ambient
polynomial jet norm to the weighted pullback, uniformly in the polynomial. -/
theorem exists_uniform_iteratedFDeriv_polynomialJet_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ι → E →L[ℝ] ℝ) {S : Set E} [CompactSpace S] {K : Set F} (hK : IsCompact K)
    {f : F → E} {b : F → ℂ} (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ b x) (hfs : MapsTo f K S) (m : ℕ) :
    ∃ C ≥ 0, ∀ (v : PolynomialJetSpace a S m) (j : ℕ), j ≤ m → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y ↦ b y *
        (ambientPolynomial a (polynomialJetRepresentative a S m v) (f y) : ℂ)) x‖ ≤
        C * ‖v‖ := by
  have hfBound (j : Fin (m + 1)) : ∃ D, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j.val f x‖ ≤ D :=
    hK.exists_bound_of_continuousOn fun x hx ↦
      ((hf x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  have hbBound (j : Fin (m + 1)) : ∃ D, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j.val b x‖ ≤ D :=
    hK.exists_bound_of_continuousOn fun x hx ↦
      ((hb x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose D hD using hfBound
  choose B hB using hbBound
  let d := 1 + ∑ j, max 0 (D j)
  let e := ∑ j, max 0 (B j)
  have hd : 1 ≤ d := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  have he : 0 ≤ e := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hdf (j : ℕ) (hj : j ≤ m) (x : F) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ d := by
    let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    calc
      _ ≤ D k := hD k x hx
      _ ≤ max 0 (D k) := le_max_right _ _
      _ ≤ ∑ k, max 0 (D k) :=
        Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ k)
      _ ≤ d := le_add_of_nonneg_left zero_le_one
  have hdb (j : ℕ) (hj : j ≤ m) (x : F) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ j b x‖ ≤ e := by
    let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hB k x hx).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ k)))
  let c (j : ℕ) := ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * e * ((j - i).factorial * d ^ (j - i))
  have hc (j : ℕ) : 0 ≤ c j := by
    unfold c
    positivity
  refine ⟨∑ j : Fin (m + 1), c j.val, Finset.sum_nonneg (fun _ _ ↦ hc _), ?_⟩
  intro v j hj x hx
  let q := ambientPolynomial a (polynomialJetRepresentative a S m v)
  let g : E → ℂ := Complex.ofRealCLM ∘ q
  have hq := contDiff_ambientPolynomial a (polynomialJetRepresentative a S m v)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hq
  have hgBound (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDeriv ℝ k g (f x)‖ ≤ ‖v‖ := by
    rw [show g = Complex.ofRealLI ∘ q from rfl,
      LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI hq.contDiffAt (by simp)]
    exact norm_iteratedFDeriv_polynomialJetRepresentative_le a v hk ⟨f x, hfs hx⟩
  have hpull (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ ((k.factorial : ℝ) * d ^ k) * ‖v‖ := by
    rw [mul_assoc, mul_comm (d ^ k) ‖v‖, ← mul_assoc]
    exact norm_iteratedFDeriv_comp_of_contDiffAt (hf x hx) hg
      (fun l hl ↦ hgBound l (hl.trans hk)) (fun l hl hl' ↦
        (hdf l (hl'.trans hk) x hx).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hd hl))
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i b x‖ *
        ‖iteratedFDeriv ℝ (j - i) (g ∘ f) x‖ :=
      norm_iteratedFDeriv_mul_of_contDiffAt (hb x hx) (hg.contDiffAt.comp x (hf x hx))
    _ ≤ c j * ‖v‖ := by
      dsimp only [c]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun i hi ↦ ?_)
      rw [mul_assoc ((j.choose i : ℝ) * e)]
      gcongr
      · exact hdb i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj) x hx
      · exact hpull (j - i) ((Nat.sub_le _ _).trans hj)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ c i.val) (fun i _ ↦ hc i.val)
        (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))) (norm_nonneg v)

end PolynomialJets

/-- The slow and fast phase coordinates in the complex plane. -/
abbrev WeylPhaseAmbient := ℂ × ℂ

/-- The two circles embedded by their cosine and sine coordinates. -/
noncomputable def weylPhaseEmbedding (θ : Real.Angle × Real.Angle) : WeylPhaseAmbient :=
  ((θ.1.toCircle : ℂ), (θ.2.toCircle : ℂ))

/-- The real and imaginary coordinates of the phase embedding are cosine and sine. -/
theorem weylPhaseEmbedding_eq (θ : Real.Angle × Real.Angle) :
    weylPhaseEmbedding θ =
      ((θ.1.cos : ℂ) + θ.1.sin * Complex.I, (θ.2.cos : ℂ) + θ.2.sin * Complex.I) := by
  exact Prod.ext (Real.Angle.coe_toCircle θ.1) (Real.Angle.coe_toCircle θ.2)

/-- The sine-cosine embedding distinguishes both angles modulo their periods. -/
theorem injective_weylPhaseEmbedding : Function.Injective weylPhaseEmbedding := by
  intro θ φ h
  have h₁ := congrArg (fun z : WeylPhaseAmbient ↦ (Complex.arg z.1 : Real.Angle)) h
  have h₂ := congrArg (fun z : WeylPhaseAmbient ↦ (Complex.arg z.2 : Real.Angle)) h
  exact Prod.ext (by simpa [weylPhaseEmbedding] using h₁) (by simpa [weylPhaseEmbedding] using h₂)

/-- The embedded phase torus. -/
noncomputable def weylPhaseTorus : Set WeylPhaseAmbient :=
  Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) 1

/-- The two embedded phase values belong to the phase torus. -/
theorem weylPhaseEmbedding_mem (θ : Real.Angle × Real.Angle) :
    weylPhaseEmbedding θ ∈ weylPhaseTorus :=
  ⟨θ.1.toCircle.property, θ.2.toCircle.property⟩

/-- The embedded torus is compact. -/
theorem isCompact_weylPhaseTorus : IsCompact weylPhaseTorus :=
  (isCompact_sphere _ _).prod (isCompact_sphere _ _)

/-- Ambient phase, position, direction and compactified scale coordinates. -/
abbrev WeylTestAmbient := WeylPhaseAmbient × Space × Space × (ℝ × ℝ)

/-- The compact product for a specified direction set. -/
noncomputable def weylPolynomialTestSet (r : ℝ) (D : Set Space) : Set WeylTestAmbient :=
  weylPhaseTorus ×ˢ (Metric.closedBall 0 r ×ˢ (D ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))

/-- The phase-space test product is compact for every compact direction set. -/
theorem isCompact_weylPolynomialTestSet (r : ℝ) {D : Set Space} (hD : IsCompact D) :
    IsCompact (weylPolynomialTestSet r D) :=
  isCompact_weylPhaseTorus.prod ((isCompact_closedBall _ _).prod
    (hD.prod (isCompact_Icc.prod isCompact_Icc)))

private noncomputable def prodCoordinates
    {E F ι κ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    (a : ι → E →L[ℝ] ℝ) (b : κ → F →L[ℝ] ℝ) : ι ⊕ κ → E × F →L[ℝ] ℝ
  | .inl i => (a i).comp (ContinuousLinearMap.fst ℝ E F)
  | .inr i => (b i).comp (ContinuousLinearMap.snd ℝ E F)

private theorem injective_prodCoordinates
    {E F ι κ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {a : ι → E →L[ℝ] ℝ} {b : κ → F →L[ℝ] ℝ}
    (ha : Function.Injective (fun x i ↦ a i x)) (hb : Function.Injective (fun x i ↦ b i x)) :
    Function.Injective (fun x i ↦ prodCoordinates a b i x) := by
  intro x y h
  exact Prod.ext (ha (funext fun i ↦ congrFun h (.inl i)))
    (hb (funext fun i ↦ congrFun h (.inr i)))

private noncomputable def complexCoordinates : Bool → ℂ →L[ℝ] ℝ
  | false => Complex.reCLM
  | true => Complex.imCLM

private theorem injective_complexCoordinates :
    Function.Injective (fun z i ↦ complexCoordinates i z) := by
  intro z w h
  exact Complex.ext (congrFun h false) (congrFun h true)

/-- Indices for the ambient coordinate polynomials. -/
abbrev WeylTestCoordinate := (Bool ⊕ Bool) ⊕ (Fin 3 ⊕ (Fin 3 ⊕ (Unit ⊕ Unit)))

/-- Coordinate projections onto the two phase pairs, position, direction and scales. -/
noncomputable def weylTestCoordinates : WeylTestCoordinate → WeylTestAmbient →L[ℝ] ℝ :=
  prodCoordinates (prodCoordinates complexCoordinates complexCoordinates)
    (prodCoordinates (EuclideanSpace.proj (𝕜 := ℝ))
      (prodCoordinates (EuclideanSpace.proj (𝕜 := ℝ))
        (prodCoordinates (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
          (fun _ ↦ ContinuousLinearMap.id ℝ ℝ))))

/-- Ambient coordinates distinguish points of every compact test product. -/
theorem injective_weylTestCoordinates :
    Function.Injective (fun x i ↦ weylTestCoordinates i x) := by
  have he : Function.Injective (fun x : Space ↦ fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i x) := by
    intro x y h
    exact PiLp.ext fun i ↦ congrFun h i
  have hr : Function.Injective (fun x : ℝ ↦ fun _ : Unit ↦ (ContinuousLinearMap.id ℝ ℝ) x) :=
    fun _ _ h ↦ congrFun h ()
  exact injective_prodCoordinates
    (injective_prodCoordinates injective_complexCoordinates injective_complexCoordinates)
    (injective_prodCoordinates he (injective_prodCoordinates he (injective_prodCoordinates hr hr)))

/-- Polynomial jets restrict densely on the compact phase-space product, in
particular for the direction sphere and for the closed direction ball. -/
theorem denseRange_weylPolynomialRestriction
    {S : Set WeylTestAmbient} [CompactSpace S] {r : ℝ} {D : Set Space}
    [CompactSpace (weylPolynomialTestSet r D)] (h : weylPolynomialTestSet r D ⊆ S) (m : ℕ) :
    DenseRange (polynomialJetRestriction weylTestCoordinates h m) :=
  denseRange_polynomialJetRestriction weylTestCoordinates h m
    (fun _ _ he ↦ Subtype.ext (injective_weylTestCoordinates he))

/-- The enclosing ambient box defined by coordinate inequalities. -/
noncomputable def weylPolynomialBox (R : ℝ) : Set WeylTestAmbient :=
  (ContinuousLinearMap.pi weylTestCoordinates) ⁻¹'
    Icc (fun _ ↦ -R) (fun _ ↦ R)

/-- Every finite coordinate box is compact in the ambient space. -/
theorem isCompact_weylPolynomialBox (R : ℝ) : IsCompact (weylPolynomialBox R) := by
  let A := ContinuousLinearMap.pi weylTestCoordinates
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp
    injective_weylTestCoordinates
  exact (hK.isClosedEmbedding A.uniformContinuous).isCompact_preimage isCompact_Icc

instance instCompactSpaceWeylPolynomialBox (R : ℝ) :
    CompactSpace (weylPolynomialBox R) :=
  isCompact_iff_compactSpace.1 (isCompact_weylPolynomialBox R)

instance instCompactSpaceWeylPolynomialTestSetClosedBall (r : ℝ) :
    CompactSpace (weylPolynomialTestSet r (Metric.closedBall 0 1)) :=
  isCompact_iff_compactSpace.1 (isCompact_weylPolynomialTestSet r (isCompact_closedBall _ _))

instance instCompactSpaceWeylPolynomialTestSetSphere (r : ℝ) :
    CompactSpace (weylPolynomialTestSet r (Metric.sphere 0 1)) :=
  isCompact_iff_compactSpace.1 (isCompact_weylPolynomialTestSet r (isCompact_sphere _ _))

/-- Every compact ambient set lies in one of the coordinate boxes. -/
theorem exists_subset_weylPolynomialBox {S : Set WeylTestAmbient} (hS : IsCompact S) :
    ∃ R ≥ 0, S ⊆ weylPolynomialBox R := by
  let A := ContinuousLinearMap.pi weylTestCoordinates
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn A.continuous.continuousOn
  refine ⟨max 0 R, le_max_left _ _, fun x hx ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have h := (norm_le_pi_norm (A x) i).trans ((hR x hx).trans (le_max_right 0 R))
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using h)).1
  · have h := (norm_le_pi_norm (A x) i).trans ((hR x hx).trans (le_max_right 0 R))
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using h)).2

/-- A single ambient box encloses the ball-direction test product and its
sphere-direction subset. -/
theorem exists_weylPolynomialBox (r : ℝ) :
    ∃ R ≥ 0, weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R ∧
      weylPolynomialTestSet r (Metric.sphere 0 1) ⊆ weylPolynomialBox R := by
  obtain ⟨R, hR, h⟩ := exists_subset_weylPolynomialBox
    (isCompact_weylPolynomialTestSet r (isCompact_closedBall _ _))
  refine ⟨R, hR, h, fun x hx ↦ h ?_⟩
  exact ⟨hx.1, hx.2.1, Metric.sphere_subset_closedBall hx.2.2.1, hx.2.2.2⟩

private abbrev PolynomialSpatialParameters :=
  WeylPhaseAmbient × Space × (ℝ × Space) × (ℝ × ℝ)

private def normalizedPolynomialCovectors : Set (ℝ × Space) :=
  {w | w.1 ^ 2 + ‖w.2‖ ^ 2 = 1}

private theorem isCompact_normalizedPolynomialCovectors :
    IsCompact normalizedPolynomialCovectors := by
  have hc : IsClosed normalizedPolynomialCovectors :=
    isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)) continuous_const
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : Space) 1)).of_isClosed_subset hc ?_
  intro w hw
  change w.1 ^ 2 + ‖w.2‖ ^ 2 = 1 at hw
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · nlinarith only [hw, sq_nonneg ‖w.2‖]
  · nlinarith only [hw, sq_nonneg ‖w.2‖]
  · rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hw, sq_nonneg w.1, norm_nonneg w.2]

private theorem normalizedPolynomialCovectors_mem (ξ : Space) :
    ((japaneseBracket ξ)⁻¹, (japaneseBracket ξ)⁻¹ • ξ) ∈ normalizedPolynomialCovectors := by
  have hs : japaneseBracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]
  change (japaneseBracket ξ)⁻¹ ^ 2 + ‖(japaneseBracket ξ)⁻¹ • ξ‖ ^ 2 = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos ξ).le)]
  field_simp
  rw [← hs, div_self (pow_ne_zero _ (japaneseBracket_pos ξ).ne')]

private noncomputable def polynomialWeylCoordinates
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (w : PolynomialSpatialParameters × Space) : WeylTestAmbient :=
  let (p, d, (s, v), u, l) := w.1
  let r := Real.sqrt (s ^ 2 + ⟪v, B (p, w.2) v⟫_ℝ)
  (p, w.2, d, compactScaleMul u r, compactScaleMul l r)

private theorem compactScaleMul_mem_Icc {u r : ℝ} (hu : u ∈ Icc 0 1) (hr : 0 < r) :
    compactScaleMul u r ∈ Icc 0 1 := by
  have hd := compactScaleMul_pos_denominator hu hr
  unfold compactScaleMul
  exact ⟨div_nonneg (mul_nonneg hu.1 hr.le) hd.le,
    (div_le_one hd).2 (by linarith [hu.2])⟩

private theorem contDiffAt_polynomialWeylCoordinates
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hB : ContDiff ℝ ∞ B)
    {p : WeylPhaseAmbient} {d v y : Space} {s u l : ℝ}
    (hr : 0 < s ^ 2 + ⟪v, B (p, y) v⟫_ℝ) (hu : u ∈ Icc 0 1) (hl : l ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (polynomialWeylCoordinates B) ((p, d, (s, v), u, l), y) := by
  let x : PolynomialSpatialParameters × Space := ((p, d, (s, v), u, l), y)
  let r (w : PolynomialSpatialParameters × Space) :=
    Real.sqrt (w.1.2.2.1.1 ^ 2 + ⟪w.1.2.2.1.2, B (w.1.1, w.2) w.1.2.2.1.2⟫_ℝ)
  have hs : ContDiffAt ℝ ∞ r x := by
    have harg : ContDiff ℝ ∞ (fun w : PolynomialSpatialParameters × Space ↦
        B (w.1.1, w.2) w.1.2.2.1.2) := by fun_prop
    exact (Real.contDiffAt_sqrt hr.ne').comp x
      (((by fun_prop : ContDiff ℝ ∞ (fun w : PolynomialSpatialParameters × Space ↦
        w.1.2.2.1.1 ^ 2)).add ((by fun_prop : ContDiff ℝ ∞
        (fun w : PolynomialSpatialParameters × Space ↦ w.1.2.2.1.2)).inner ℝ
          harg)).contDiffAt)
  have hscale (e : PolynomialSpatialParameters × Space → ℝ) (he : ContDiff ℝ ∞ e)
      (he₀ : e x ∈ Icc 0 1) :
      ContDiffAt ℝ ∞ (fun w ↦ compactScaleMul (e w) (r w)) x := by
    unfold compactScaleMul
    apply (he.contDiffAt.mul hs).div
      ((contDiffAt_const.sub he.contDiffAt).add (he.contDiffAt.mul hs))
    exact (compactScaleMul_pos_denominator he₀ (Real.sqrt_pos.2 hr)).ne'
  have hfirst := hscale (fun w ↦ w.1.2.2.2.1) (by fun_prop) hu
  have hsecond := hscale (fun w ↦ w.1.2.2.2.2) (by fun_prop) hl
  exact contDiffAt_fst.fst.prodMk
    (contDiffAt_snd.prodMk (contDiffAt_fst.snd.fst.prodMk (hfirst.prodMk hsecond)))

private theorem norm_iteratedFDeriv_polynomial_spatial_slice
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F × Space → G} {p : F} {y : Space}
    (hf : ContDiffAt ℝ ∞ f (p, y)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z ↦ f (p, z)) y‖ ≤ ‖iteratedFDeriv ℝ j f (p, y)‖ := by
  let L := ContinuousLinearMap.inr ℝ F Space
  let g := fun w : F × Space ↦ f ((p, 0) + w)
  have hpoint : (p, 0) + L y = (p, y) := by simp [L]
  have hg : ContDiffAt ℝ ∞ g (L y) := by
    apply ContDiffAt.comp (L y) (f := fun w : F × Space ↦ (p, 0) + w) _
      (contDiff_const.add contDiff_id).contDiffAt
    rwa [hpoint]
  have heq : (fun z ↦ f (p, z)) = g ∘ L := by
    funext z
    change f (p, z) = f ((p, 0) + (0, z))
    simp
  obtain ⟨V, hV, hgV⟩ := hg.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hUV, hU, hx⟩ := mem_nhds_iff.mp hV
  have hpre := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (hgV.mono hUV) hU.uniqueDiffOn
    hpre.uniqueDiffOn hx (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hpre hx, iteratedFDerivWithin_of_isOpen j hU hx] at h
  rw [heq, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ F Space
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans_eq ?_
  rw [iteratedFDeriv_comp_add_left, hpoint]

/-- Each compact jet defines a globally smooth ambient test function. -/
noncomputable def weylPolynomialTest {S : Set WeylTestAmbient} {m : ℕ}
    (v : PolynomialJetSpace weylTestCoordinates S m) : WeylTestAmbient → ℝ :=
  ambientPolynomial weylTestCoordinates (polynomialJetRepresentative weylTestCoordinates S m v)

/-- The polynomial representatives are smooth on the entire ambient space. -/
theorem contDiff_weylPolynomialTest {S : Set WeylTestAmbient} {m : ℕ}
    (v : PolynomialJetSpace weylTestCoordinates S m) :
    ContDiff ℝ ∞ (weylPolynomialTest v) :=
  contDiff_ambientPolynomial _ _

/-- The restriction hypothesis in the evaluated Riesz theorem is realized on
the direction-ball product by the point with the given coordinates. -/
theorem exists_restrict_weylPolynomialTest {S : Set WeylTestAmbient} [CompactSpace S]
    {r : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S) {m : ℕ}
    {p : WeylPhaseAmbient} (hp : p ∈ weylPhaseTorus)
    {y : Space} (hy : y ∈ Metric.closedBall 0 r) {d : Space} (hd : ‖d‖ ≤ 1)
    {u l : ℝ} (hu : u ∈ Icc 0 1) (hl : l ∈ Icc 0 1) :
    ∃ x : weylPolynomialTestSet r (Metric.closedBall 0 1),
      ∀ v : PolynomialJetSpace weylTestCoordinates S m,
        weylPolynomialTest v (p, y, d, u, l) =
          polynomialJetRestriction weylTestCoordinates hXS m v x := by
  let x : weylPolynomialTestSet r (Metric.closedBall 0 1) :=
    ⟨(p, y, d, u, l), hp, hy, by simpa only [Metric.mem_closedBall, dist_zero_right] using hd,
      hu, hl⟩
  exact ⟨x, fun v ↦ (polynomialJetRestriction_apply weylTestCoordinates hXS m v x).symm⟩

/-- The spatial jets of the actual direction-dependent symbol are bounded by
the corresponding ambient polynomial norm, uniformly in the two scales. -/
theorem exists_uniform_spatial_jet_weylPolynomialTest
    {S : Set WeylTestAmbient} [CompactSpace S] {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρb : ∀ ξ, ‖ρ ξ‖ ≤ 1) (m : ℕ) :
    ∃ C ≥ 0, ∀ (v : PolynomialJetSpace weylTestCoordinates S m)
      (p : WeylPhaseAmbient), p ∈ weylPhaseTorus → ∀ H ≥ 0, ∀ N > 0, ∀ (ξ : Space)
      (j : ℕ), j ≤ m → ∀ y,
        ‖iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ
          (fun x ↦ (weylPolynomialTest v x : ℂ)) p H N ξ) y‖ ≤ C * ‖v‖ := by
  let U : Set PolynomialSpatialParameters :=
    weylPhaseTorus ×ˢ (Metric.closedBall (0 : Space) 1 ×ˢ
      (normalizedPolynomialCovectors ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
  have hU : IsCompact U := isCompact_weylPhaseTorus.prod ((isCompact_closedBall _ _).prod
    (isCompact_normalizedPolynomialCovectors.prod (isCompact_Icc.prod isCompact_Icc)))
  let K := Metric.closedBall (0 : Space) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hpos (w : PolynomialSpatialParameters × Space) (hw : w ∈ U ×ˢ K) :
      0 < w.1.2.2.1.1 ^ 2 + ⟪w.1.2.2.1.2, B (w.1.1, w.2) w.1.2.2.1.2⟫_ℝ := by
    obtain ⟨⟨hp, _, hn, _, _⟩, _⟩ := hw
    change w.1.2.2.1.1 ^ 2 + ‖w.1.2.2.1.2‖ ^ 2 = 1 at hn
    have he := hEll w.1.1 hp w.2 w.1.2.2.1.2
    rcases eq_or_lt_of_le (sq_nonneg ‖w.1.2.2.1.2‖) with hv | hv
    · rw [← hv, add_zero] at hn
      rw [← hv, mul_zero] at he
      rw [hn]
      exact add_pos_of_pos_of_nonneg zero_lt_one he
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) ((mul_pos hc hv).trans_le he)
  have hf (w : PolynomialSpatialParameters × Space) (hw : w ∈ U ×ˢ K) :
      ContDiffAt ℝ ∞ (polynomialWeylCoordinates B) w :=
    contDiffAt_polynomialWeylCoordinates hB (hpos w hw) hw.1.2.2.2.1 hw.1.2.2.2.2
  have hm : MapsTo (polynomialWeylCoordinates B) (U ×ˢ K) S := by
    intro w hw
    have hr := Real.sqrt_pos.2 (hpos w hw)
    apply hXS
    exact ⟨hw.1.1, hw.2, hw.1.2.1, compactScaleMul_mem_Icc hw.1.2.2.2.1 hr,
      compactScaleMul_mem_Icc hw.1.2.2.2.2 hr⟩
  obtain ⟨C, hC, hjet⟩ := exists_uniform_iteratedFDeriv_polynomialJet_pullback
    weylTestCoordinates (hU.prod hK) hf (fun _ _ ↦ (hχ.comp contDiff_snd).contDiffAt) hm m
  refine ⟨C, hC, fun v p hp H hH N hN ξ j hj y ↦ ?_⟩
  let Q (x : WeylTestAmbient) : ℂ := weylPolynomialTest v x
  let f (w : PolynomialSpatialParameters × Space) :=
    χ w.2 * Q (polynomialWeylCoordinates B w)
  let d : Space := ‖ξ‖⁻¹ • ξ
  let J := japaneseBracket ξ
  let a : PolynomialSpatialParameters :=
    (p, d, (J⁻¹, J⁻¹ • ξ), twoScaleCoordinates (H * J) N)
  have hJ : 0 < J := japaneseBracket_pos ξ
  have hd : ‖d‖ ≤ 1 := by
    rw [show ‖d‖ = ‖ξ‖⁻¹ * ‖ξ‖ by
      dsimp only [d]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with hz | hz
    · simp only [← hz, inv_zero, mul_zero, zero_le_one]
    · exact (inv_mul_le_one₀ hz).2 le_rfl
  have hcoord (k : ℝ) (hk : 0 ≤ k) : k / (1 + k) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hk := mul_nonneg hH hJ.le
  have ha : a ∈ U := ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using hd,
    normalizedPolynomialCovectors_mem ξ, hcoord _ hk, hcoord _ (div_nonneg hk hN.le)⟩
  have heq : compactWeylTestWithDirection B χ ρ Q p H N ξ =
      ρ ξ • (fun z ↦ f (a, z)) := by
    funext z
    let L := Real.sqrt (1 + ⟪ξ, B (p, z) ξ⟫_ℝ)
    have hL : 0 < L := Real.sqrt_pos.2
      (by linarith only [(mul_nonneg hc.le (sq_nonneg ‖ξ‖)).trans (hEll p hp z ξ)])
    have h₁ : H * J * (L / J) = H * L := by field_simp
    have h₂ : H * J / N * (L / J) = H * L / N := by field_simp
    simp only [compactWeylTestWithDirection, compactWeylTest, f, a, polynomialWeylCoordinates,
      twoScaleCoordinates, Pi.smul_apply, smul_eq_mul]
    rw [← metric_length_div_japaneseBracket, compactScaleMul_div_one_add hk (div_pos hL hJ),
      compactScaleMul_div_one_add (div_nonneg hk hN.le) (div_pos hL hJ), h₁, h₂]
  change ‖iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N ξ) y‖ ≤ _
  by_cases hy : y ∈ K
  · have hQ : ContDiff ℝ ∞ Q := Complex.ofRealCLM.contDiff.comp (contDiff_weylPolynomialTest v)
    have hfx : ContDiffAt ℝ ∞ f (a, y) :=
      (hχ.comp contDiff_snd).contDiffAt.mul (hQ.contDiffAt.comp _ (hf _ ⟨ha, hy⟩))
    have hslice : ContDiffAt ℝ ∞ (fun z ↦ f (a, z)) y :=
      hfx.comp y (contDiffAt_const.prodMk contDiffAt_id)
    rw [heq, iteratedFDeriv_const_smul_apply (hslice.of_le (by simp)), norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρb ξ)).trans
      ((norm_iteratedFDeriv_polynomial_spatial_slice hfx j).trans (hjet v j hj _ ⟨ha, hy⟩))
  · have hs : tsupport (compactWeylTestWithDirection B χ ρ Q p H N ξ) ⊆ K :=
      tsupport_mul_subset_right.trans tsupport_mul_subset_left |>.trans hχK
    have hz : iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N ξ) y = 0 := by
      by_contra hn
      exact hy (hs (support_iteratedFDeriv_subset j hn))
    rw [hz, norm_zero]
    exact mul_nonneg hC (norm_nonneg v)

private noncomputable def polynomialWeylSymbol
    {T : Type*} {S : Set WeylTestAmbient}
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (p : T → WeylPhaseAmbient) (H N : T → ℝ)
    (v : PolynomialJetSpace weylTestCoordinates S 8) (t : T) (ξ : Space) : Space → ℂ :=
  compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun z ↦ (ρ z : ℂ) ^ 2)
    (fun x ↦ (weylPolynomialTest v x : ℂ)) (p t) (H t) (N t) ξ

private noncomputable def polynomialWeylAmplitude
    {T : Type*} {S : Set WeylTestAmbient}
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (p : T → WeylPhaseAmbient) (H N : T → ℝ)
    (v : PolynomialJetSpace weylTestCoordinates S 8) (x : T × Space × Space) : ℂ :=
  𝓕 (polynomialWeylSymbol B χ ρ p H N v x.1 x.2.2) x.2.1

private noncomputable def polynomialJetEvaluation
    {S : Set WeylTestAmbient} (x : S) :
    PolynomialJetSpace weylTestCoordinates S 8 →ₗ[ℝ] ℂ where
  toFun v := (v.val 0 x (fun i ↦ Fin.elim0 i) : ℝ)
  map_add' v w := by
    change ((v.val 0 x (fun i ↦ Fin.elim0 i) + w.val 0 x (fun i ↦ Fin.elim0 i) : ℝ) : ℂ) = _
    rw [Complex.ofReal_add]
  map_smul' b v := by
    change ((b * v.val 0 x (fun i ↦ Fin.elim0 i) : ℝ) : ℂ) = b • _
    rw [Complex.ofReal_mul, Complex.real_smul]

private theorem polynomialJetEvaluation_eq
    {S : Set WeylTestAmbient} (x : S) (v : PolynomialJetSpace weylTestCoordinates S 8) :
    polynomialJetEvaluation x v = (weylPolynomialTest v x : ℂ) := by
  have h := congrArg (fun w : PolynomialJetSpace weylTestCoordinates S 8 ↦
    w.val 0 x (fun i ↦ Fin.elim0 i)) (toPolynomialJet_representative weylTestCoordinates S 8 v)
  exact congrArg Complex.ofReal h.symm

private noncomputable def polynomialWeylSymbolLinear
    {T : Type*} {S : Set WeylTestAmbient} {r : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    {p : T → WeylPhaseAmbient} {H N : T → ℝ}
    (hpA : ∀ t, p t ∈ weylPhaseTorus) (hH : ∀ t, 0 ≤ H t) (hN : ∀ t, 0 < N t)
    (t : T) (ξ y : Space) :
    { L : PolynomialJetSpace weylTestCoordinates S 8 →ₗ[ℝ] ℂ //
      ∀ v, L v = polynomialWeylSymbol B χ ρ p H N v t ξ y } := by
  classical
  let K := Metric.closedBall (0 : Space) r
  by_cases hy : y ∈ K
  · let d : Space := ‖ξ‖⁻¹ • ξ
    let k := H t * Real.sqrt (1 + ⟪ξ, B (p t, y) ξ⟫_ℝ)
    have hd : ‖d‖ ≤ 1 := by
      rw [show ‖d‖ = ‖ξ‖⁻¹ * ‖ξ‖ by
        dsimp only [d]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]]
      rcases eq_or_lt_of_le (norm_nonneg ξ) with hz | hz
      · simp only [← hz, inv_zero, mul_zero, zero_le_one]
      · exact (inv_mul_le_one₀ hz).2 le_rfl
    have hcoord (q : ℝ) (hq : 0 ≤ q) : q / (1 + q) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    have hk : 0 ≤ k := mul_nonneg (hH t) (Real.sqrt_nonneg _)
    let x : S :=
      ⟨(p t, y, d, twoScaleCoordinates k (N t)), hXS ⟨hpA t, hy,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hd,
        hcoord k hk, hcoord _ (div_nonneg hk (hN t).le)⟩⟩
    refine ⟨(((ρ ξ : ℂ) ^ 2) * (χ y : ℂ)) • polynomialJetEvaluation x, fun v ↦ ?_⟩
    change (((ρ ξ : ℂ) ^ 2) * (χ y : ℂ)) * polynomialJetEvaluation x v = _
    rw [polynomialJetEvaluation_eq, mul_assoc]
    rfl
  · refine ⟨0, fun v ↦ ?_⟩
    have hz : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hχK h))
    simp [polynomialWeylSymbol, compactWeylTestWithDirection, compactWeylTest, hz]

private theorem integrable_polynomialWeyl_shift_of_spatial_jet
    {T : Type*} [MeasurableSpace T] {K : Set Space} (hK : IsCompact K)
    {D : ℝ} (hD : 0 ≤ D) {f : T → Space → Space → ℂ}
    (hf : Measurable (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2))
    (hs : ∀ t ξ, ContDiff ℝ 8 (f t ξ)) (hk : ∀ t ξ, tsupport (f t ξ) ⊆ K)
    (hj : ∀ t ξ j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (f t ξ) y‖ ≤ D)
    {u : T × Space → ℂ} (hu : Measurable u) (t : T) (ξ : Space) {M : ℝ}
    (hM : ∀ x, ‖u (t, x)‖ ≤ M) :
    Integrable (fun z ↦ 𝓕 (f t (ξ - (1 / 2 : ℝ) • z)) z * u (t, ξ - z)) := by
  let K₀ := compactFourierDecayConstant 4 K * D
  have hK₀ : 0 ≤ K₀ := mul_nonneg (by unfold compactFourierDecayConstant; positivity) hD
  have hM₀ := (norm_nonneg _).trans (hM 0)
  let a : T × Space × Space → ℂ := fun x ↦ 𝓕 (f x.1 x.2.2) x.2.1
  have ha : Measurable a := by
    have h := measurable_spatialFourierSlices (T := T × Space) hf
    have he : Measurable (fun w : T × Space × Space ↦ ((w.1, w.2.2), w.2.1)) :=
      (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
    change Measurable ((spatialFourierSlices (fun w : (T × Space) × Space ↦
      f w.1.1 w.1.2 w.2)) ∘ (fun w : T × Space × Space ↦ ((w.1, w.2.2), w.2.1)))
    exact h.comp he
  apply (integrable_japaneseBracket_neg_four.const_mul (K₀ * M)).mono'
  · have hsm : Measurable (fun z : Space ↦ (1 / 2 : ℝ) • z) :=
      measurable_id.fun_const_smul _
    have h₁ : Measurable (fun z : Space ↦ (t, z, ξ - (1 / 2 : ℝ) • z)) :=
      measurable_const.prodMk (measurable_id.prodMk (measurable_const.sub hsm))
    have h₂ : Measurable (fun z : Space ↦ (t, ξ - z)) :=
      measurable_const.prodMk (measurable_const.sub measurable_id)
    exact ((ha.comp h₁).mul (hu.comp h₂)).aestronglyMeasurable
  · refine .of_forall fun z ↦ ?_
    rw [norm_mul]
    let η := ξ - (1 / 2 : ℝ) • z
    have hd : ‖𝓕 (f t η) z‖ ≤ K₀ * japaneseBracket z ^ (-8 : ℤ) :=
      norm_fourier_le_compact_derivative_bound (n := 4) hK (hs t η) (hk t η) (hj t η) z
    have hpow : japaneseBracket z ^ (-8 : ℤ) ≤ japaneseBracket z ^ (-4 : ℤ) :=
      zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)
    change ‖𝓕 (f t η) z‖ * ‖u (t, ξ - z)‖ ≤
      (K₀ * M) * japaneseBracket z ^ (-4 : ℤ)
    calc
      _ ≤ (K₀ * japaneseBracket z ^ (-8 : ℤ)) * M :=
        mul_le_mul hd (hM _) (norm_nonneg _) (mul_nonneg hK₀
          (zpow_nonneg (japaneseBracket_pos z).le _))
      _ ≤ (K₀ * japaneseBracket z ^ (-4 : ℤ)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK₀) hM₀
      _ = _ := by ring

private theorem exists_polynomialWeylPairing_bounds
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} [CompactSpace S] {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) :
    ∃ C ≥ 0, ∀ (v : PolynomialJetSpace weylTestCoordinates S 8)
      {p : T → WeylPhaseAmbient} {H N : T → ℝ}, Measurable p →
      (∀ t, p t ∈ weylPhaseTorus) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) →
      ∀ {u : T × Space → ℂ}, Measurable u → MemLp u 2 (τ.prod volume) →
      let a := polynomialWeylAmplitude B χ ρ p H N v
      (‖evaluatedWeylPairing τ B χ ρ (weylPolynomialTest v) p H N u‖ ≤
        C * ‖v‖ * lpNorm u 2 (τ.prod volume) ^ 2) ∧
      MemLp (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ∧
      (∀ t ξ, Integrable (polynomialWeylSymbol B χ ρ p H N v t ξ)) ∧
      (∀ t ξ M, (∀ x, ‖u (t, x)‖ ≤ M) →
        Integrable (fun z ↦ a (t, z, ξ - (1 / 2 : ℝ) • z) * u (t, ξ - z))) := by
  let K : Set Space := Metric.closedBall 0 r
  have hK : IsCompact K := isCompact_closedBall _ _
  let χc (y : Space) : ℂ := χ y
  let ρc (ξ : Space) : ℂ := (ρ ξ : ℂ) ^ 2
  have hχc : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hχcK : tsupport χc ⊆ K := by
    apply subset_trans _ hχK
    apply closure_mono
    intro y hy hz
    exact hy (by simp [χc, hz])
  have hρc (ξ : Space) : ‖ρc ξ‖ ≤ 1 := by
    simp only [ρc, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hρb ξ) 2
  obtain ⟨D, hD, hj⟩ := exists_uniform_spatial_jet_weylPolynomialTest
    hXS hc hEll hB hχc hχcK hρc 8
  let W (z : Space) := compactFourierDecayConstant 4 K * japaneseBracket z ^ (-8 : ℤ)
  have hW (z : Space) : 0 ≤ W z := by
    apply mul_nonneg _ (zpow_nonneg (japaneseBracket_pos z).le _)
    unfold compactFourierDecayConstant
    positivity
  let I := ∫ z : Space, W z
  have hI : 0 ≤ I := integral_nonneg hW
  refine ⟨I * D, mul_nonneg hI hD, ?_⟩
  intro v p H N hp hpA hHm hH hNm hN u hu hu₂
  let Q (x : WeylTestAmbient) : ℂ := weylPolynomialTest v x
  let f := polynomialWeylSymbol B χ ρ p H N v
  have hQ : ContDiff ℝ ∞ Q := Complex.ofRealCLM.contDiff.comp (contDiff_weylPolynomialTest v)
  have hf : Measurable (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2) := by
    have hχm := hχc.continuous.measurable
    have hQm := hQ.continuous.measurable
    have hρm : Measurable ρc := (Complex.continuous_ofReal.measurable.comp hρ).pow_const 2
    have hbe : Continuous (fun w : (WeylPhaseAmbient × Space) × Space ↦ B w.1 w.2) :=
      (hB.continuous.comp continuous_fst).clm_apply continuous_snd
    have hb := hbe.measurable.comp
      (((hp.comp measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)
    have hq : Measurable (fun w : (T × Space) × Space ↦
        Real.sqrt (1 + ⟪w.1.2, B (p w.1.1, w.2) w.1.2⟫_ℝ)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.add
        (continuous_inner.measurable.comp (measurable_fst.snd.prodMk hb)))
    change Measurable (fun w : (T × Space) × Space ↦
      compactWeylTestWithDirection B χc ρc Q (p w.1.1) (H w.1.1) (N w.1.1) w.1.2 w.2)
    unfold compactWeylTestWithDirection compactWeylTest twoScaleCoordinates
    fun_prop
  have hs (t : T) (ξ : Space) : ContDiff ℝ 8 (f t ξ) := by
    have hb : ContDiff ℝ ∞ (fun y ↦ B (p t, y) ξ) :=
      (hB.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    have hq : ContDiff ℝ ∞ (fun y ↦ 1 + ⟪ξ, B (p t, y) ξ⟫_ℝ) :=
      contDiff_const.add (contDiff_const.inner ℝ hb)
    have hell (y : Space) : 0 ≤ ⟪ξ, B (p t, y) ξ⟫_ℝ :=
      (mul_nonneg hc.le (sq_nonneg ‖ξ‖)).trans (hEll (p t) (hpA t) y ξ)
    have hlen := hq.sqrt (fun y ↦ (show 0 < 1 + ⟪ξ, B (p t, y) ξ⟫_ℝ from
      add_pos_of_pos_of_nonneg zero_lt_one (hell y)).ne')
    let k (y : Space) := H t * Real.sqrt (1 + ⟪ξ, B (p t, y) ξ⟫_ℝ)
    have hk : ContDiff ℝ ∞ k := contDiff_const.mul hlen
    have hkn (y : Space) : 0 ≤ k y := mul_nonneg (hH t) (Real.sqrt_nonneg _)
    have hl : ContDiff ℝ ∞ (fun y ↦ k y / N t) := hk.div_const _
    have hln (y : Space) : 0 ≤ k y / N t := div_nonneg (hkn y) (hN t).le
    have hscale₁ := hk.div (contDiff_const.add hk)
      (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hkn y)).ne')
    have hscale₂ := hl.div (contDiff_const.add hl)
      (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hln y)).ne')
    have hF : ContDiff ℝ ∞ (f t ξ) :=
      contDiff_const.mul (hχc.mul (hQ.comp (contDiff_const.prodMk
        (contDiff_id.prodMk (contDiff_const.prodMk (hscale₁.prodMk hscale₂))))))
    exact hF.of_le (by simp)
  have hsf (t : T) (ξ : Space) : tsupport (f t ξ) ⊆ K :=
    (tsupport_mul_subset_right.trans tsupport_mul_subset_left).trans hχcK
  have hb (t : T) (ξ : Space) (j : ℕ) (hle : j ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ j (f t ξ) y‖ ≤ D * ‖v‖ :=
    hj v (p t) (hpA t) (H t) (hH t) (N t) (hN t) ξ j hle y
  let a := polynomialWeylAmplitude B χ ρ p H N v
  have hV := memLp_timeWeylShiftIntegral_of_uniform_spatial_jet hK
    (mul_nonneg hD (norm_nonneg v)) hf hs hsf hb hu hu₂
  have hfactor : (∫ z : Space, compactFourierDecayConstant 4 K * (D * ‖v‖) *
      japaneseBracket z ^ (-8 : ℤ)) = I * (D * ‖v‖) := by
    change _ = (∫ z : Space, W z) * (D * ‖v‖)
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by dsimp [W]; ring
  change MemLp (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ∧
    lpNorm (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ≤
      (∫ z : Space, compactFourierDecayConstant 4 K * (D * ‖v‖) *
        japaneseBracket z ^ (-8 : ℤ)) * lpNorm u 2 (τ.prod volume) at hV
  rw [hfactor] at hV
  refine ⟨?_, hV.1, fun t ξ ↦ (hs t ξ).continuous.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_closure) (hsf t ξ)), ?_⟩
  · rw [Real.norm_eq_abs, evaluatedWeylPairing]
    calc
      _ ≤ lpNorm (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) *
          lpNorm u 2 (τ.prod volume) := abs_re_integral_mul_conj_le hV.1 hu₂
      _ ≤ _ := (mul_le_mul_of_nonneg_right hV.2 lpNorm_nonneg).trans_eq (by ring)
  · intro t ξ M hM
    exact integrable_polynomialWeyl_shift_of_spatial_jet hK (mul_nonneg hD (norm_nonneg v))
      hf hs hsf hb hu t ξ hM

/-- The actual real Weyl pairing is bounded in the order-eight polynomial jet
norm. The constant depends on the enclosing box, cutoff, and metric. -/
theorem exists_bound_evaluatedWeylPairing_weylPolynomialTest
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} [CompactSpace S] {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) :
    ∃ C ≥ 0, ∀ (v : PolynomialJetSpace weylTestCoordinates S 8)
      {p : T → WeylPhaseAmbient} {H N : T → ℝ}, Measurable p →
      (∀ t, p t ∈ weylPhaseTorus) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) →
      ∀ {u : T × Space → ℂ}, Measurable u → MemLp u 2 (τ.prod volume) →
      ‖evaluatedWeylPairing τ B χ ρ (weylPolynomialTest v) p H N u‖ ≤
        C * ‖v‖ * lpNorm u 2 (τ.prod volume) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_polynomialWeylPairing_bounds (τ := τ)
    hXS hc hEll hB hχ hχK hρ hρb
  exact ⟨C, hC, fun v _ _ _ hp hpA hHm hH hNm hN _ hu hu₂ ↦
    (hb v hp hpA hHm hH hNm hN hu hu₂).1⟩

/-- The evaluated polynomial Weyl pairings of Schwartz slices form a
bounded real linear functional on the order-eight ambient jet space. -/
theorem exists_linear_evaluatedWeylPairing_weylPolynomialTest
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} [CompactSpace S] {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) :
    ∃ C ≥ 0, ∀ {p : T → WeylPhaseAmbient} {H N : T → ℝ}, Measurable p →
      (∀ t, p t ∈ weylPhaseTorus) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) → ∀ w : T → 𝓢(Space, ℂ),
      let u := fun x : T × Space ↦ w x.1 x.2
      Measurable u → MemLp u 2 (τ.prod volume) →
      ∃ L : PolynomialJetSpace weylTestCoordinates S 8 →ₗ[ℝ] ℝ,
        ∀ v, L v = evaluatedWeylPairing τ B χ ρ (weylPolynomialTest v) p H N u ∧
          ‖L v‖ ≤ C * ‖v‖ * lpNorm u 2 (τ.prod volume) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_polynomialWeylPairing_bounds (τ := τ)
    hXS hc hEll hB hχ hχK hρ hρb
  refine ⟨C, hC, ?_⟩
  intro p H N hp hpA hHm hH hNm hN w u hu hu₂
  let J := PolynomialJetSpace weylTestCoordinates S 8
  let f := polynomialWeylSymbol (S := S) B χ ρ p H N
  let a := polynomialWeylAmplitude (S := S) B χ ρ p H N
  let V (v : J) := timeWeylShiftIntegral volume (a v) u
  let F (v : J) (x : T × Space) := V v x * conj (u x)
  have hV (v : J) := hb v hp hpA hHm hH hNm hN hu hu₂
  have hfi (v : J) (t : T) (ξ : Space) : Integrable (f v t ξ) := (hV v).2.2.1 t ξ
  have hki (v : J) (t : T) (ξ : Space) :
      Integrable (fun z ↦ a v (t, z, ξ - (1 / 2 : ℝ) • z) * u (t, ξ - z)) :=
    (hV v).2.2.2 t ξ _ (SchwartzMap.norm_le_seminorm ℝ (w t))
  have hcu : MemLp (fun x ↦ conj (u x)) 2 (τ.prod volume) :=
    hu₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu₂.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  have hFi (v : J) : Integrable (F v) (τ.prod volume) := (hV v).2.1.integrable_mul hcu
  have hfa (v v' : J) (t : T) (ξ : Space) : f (v + v') t ξ = f v t ξ + f v' t ξ := by
    funext y
    let L := polynomialWeylSymbolLinear (B := B) (ρ := ρ) hXS hχK hpA hH hN t ξ y
    change f (v + v') t ξ y = f v t ξ y + f v' t ξ y
    dsimp only [f]
    rw [← L.property (v + v'), ← L.property v, ← L.property v', map_add]
  have hfs (b : ℝ) (v : J) (t : T) (ξ : Space) : f (b • v) t ξ = b • f v t ξ := by
    funext y
    let L := polynomialWeylSymbolLinear (B := B) (ρ := ρ) hXS hχK hpA hH hN t ξ y
    change f (b • v) t ξ y = b • f v t ξ y
    dsimp only [f]
    rw [← L.property (b • v), ← L.property v, map_smul]
  have haa (v v' : J) (x : T × Space × Space) :
      a (v + v') x = a v x + a v' x := by
    change 𝓕 (f (v + v') x.1 x.2.2) x.2.1 = _
    rw [hfa]
    simp only [a, polynomialWeylAmplitude, Real.fourier_eq, Pi.add_apply, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff x.2.1).2 (hfi v x.1 x.2.2))
      ((Real.fourierIntegral_convergent_iff x.2.1).2 (hfi v' x.1 x.2.2))
  have has (b : ℝ) (v : J) (x : T × Space × Space) :
      a (b • v) x = b • a v x := by
    change 𝓕 (f (b • v) x.1 x.2.2) x.2.1 = _
    rw [hfs]
    simp only [a, f, polynomialWeylAmplitude, Real.fourier_eq, Pi.smul_apply,
      smul_comm (Real.fourierChar _) b, integral_smul]
  have hVa (v v' : J) (x : T × Space) : V (v + v') x = V v x + V v' x := by
    simp only [V, timeWeylShiftIntegral, weylShiftIntegral, haa, add_mul]
    exact integral_add (hki v x.1 x.2) (hki v' x.1 x.2)
  have hVs (b : ℝ) (v : J) (x : T × Space) : V (b • v) x = b • V v x := by
    simp only [V, timeWeylShiftIntegral, weylShiftIntegral, has, smul_mul_assoc, integral_smul]
  let L : J →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (∫ x, F v x ∂(τ.prod volume)).re
      map_add' := fun v v' ↦ by
        have h : F (v + v') = F v + F v' := funext fun x ↦ by
          simp only [F, hVa, Pi.add_apply, add_mul]
        simp only [h, Pi.add_apply, integral_add (hFi v) (hFi v'), Complex.add_re]
      map_smul' := fun b v ↦ by
        have h : F (b • v) = b • F v := funext fun x ↦ by
          simp only [F, hVs, Pi.smul_apply, smul_mul_assoc]
        simp only [h, Pi.smul_apply, Complex.real_smul, integral_const_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul] }
  exact ⟨L, fun v ↦ ⟨rfl, (hV v).1⟩⟩

/-- Bounded time-frequency input energies give a single polynomial jet bound
for the entire sequence of evaluated pairings. -/
theorem exists_uniform_bound_evaluatedWeylPairing_weylPolynomialTest
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} [CompactSpace S] {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n t, p n t ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n t, 0 ≤ H n t)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n t, 0 < N n t)
    {u : ℕ → T × Space → ℂ} (hu : ∀ n, Measurable (u n))
    (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    {M : ℝ} (hM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M) :
    ∃ C ≥ 0, ∀ n (v : PolynomialJetSpace weylTestCoordinates S 8),
      ‖evaluatedWeylPairing τ B χ ρ (weylPolynomialTest v) (p n) (H n) (N n) (u n)‖ ≤
        C * ‖v‖ := by
  obtain ⟨C, hC, hb⟩ := exists_bound_evaluatedWeylPairing_weylPolynomialTest (τ := τ)
    hXS hc hEll hB hχ hχK hρ hρb
  refine ⟨C * M ^ 2, mul_nonneg hC (sq_nonneg _), fun n v ↦ ?_⟩
  calc
    _ ≤ C * ‖v‖ * lpNorm (u n) 2 (τ.prod volume) ^ 2 :=
      hb v (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n) (hu n) (hu₂ n)
    _ ≤ C * ‖v‖ * M ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hM n) 2)
        (mul_nonneg hC (norm_nonneg v))
    _ = C * M ^ 2 * ‖v‖ := by ring

/-- A bounded sequence of Schwartz inputs yields real linear Weyl
functionals with a single bound in the order-eight jet norm. -/
theorem exists_uniform_linear_evaluatedWeylPairing_weylPolynomialTest
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} [CompactSpace S] {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n t, p n t ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n t, 0 ≤ H n t)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n t, 0 < N n t)
    (w : ℕ → T → 𝓢(Space, ℂ)) :
    let u (n : ℕ) (x : T × Space) := w n x.1 x.2
    (∀ n, Measurable (u n)) → free_of_bounded_frequencies (τ.prod volume) u →
    ∃ (L : ℕ → PolynomialJetSpace weylTestCoordinates S 8 →ₗ[ℝ] ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n v, ‖L n v‖ ≤ C * ‖v‖) ∧
      ∀ n v, L n v = evaluatedWeylPairing τ B χ ρ (weylPolynomialTest v) (p n) (H n) (N n) (u n) := by
  intro u hu huFree
  obtain ⟨M, hM⟩ := huFree.2.1
  obtain ⟨C, hC, hL⟩ := exists_linear_evaluatedWeylPairing_weylPolynomialTest (τ := τ)
    hXS hc hEll hB hχ hχK hρ hρb
  have h (n : ℕ) := hL (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n) (w n) (hu n) (huFree.1 n)
  choose L hL' using h
  refine ⟨L, C * M ^ 2, mul_nonneg hC (sq_nonneg _), fun n v ↦ ?_, fun n v ↦ (hL' n v).1⟩
  calc
    _ ≤ C * ‖v‖ * lpNorm (u n) 2 (τ.prod volume) ^ 2 := (hL' n v).2
    _ ≤ C * ‖v‖ * M ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hM n) 2)
        (mul_nonneg hC (norm_nonneg v))
    _ = C * M ^ 2 * ‖v‖ := by ring

end NLW
