module

public import NLW.Scalar.SignExclusion
public import NLW.Scalar.SignPath
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum

/-! # Class (ii) exclusion from the original stationary measures

The control graph is formed from conull sets of original states on both copies.
Closing it and filling its fibers permits controlled trajectory selection. Projection
preserves the class (ii) control conditions, the magnitude equation, and the action.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace NLW

/-- The separation threshold for class (ii). -/
@[expose] noncomputable def classTwoThreshold : ℝ := 1 / 8

private theorem classTwoThreshold_pos : 0 < classTwoThreshold := by
  norm_num [classTwoThreshold]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original class (ii) path conditions on an ambient state and its control.
The direction and magnitude are coordinates of the original state, including at
zero. The small-magnitude modulus is common to the separated time intervals. -/
@[expose] def is_classTwoPath (K : Set E) (k : E → ℝ) (M C w b : ℝ)
    (A : E → ℝ →ᵃ[ℝ] (E × ℝ)) (x : ℝ → E) (v : ℝ → ℝ) : Prop :=
  MapsTo x univ K ∧ (∀ t, k (x t) ∈ Icc 0 M) ∧ Measurable v ∧
    (∀ a b, AbsolutelyContinuousOnInterval x a b) ∧ (∀ᵐ t, |v t| ≤ C) ∧
    (∀ᵐ t, HasDerivAt x (A (x t) (v t)).1 t) ∧
    ∃ ρ : ℝ → ℝ, Monotone ρ ∧ (∀ r, 0 ≤ ρ r) ∧ ρ 0 = 0 ∧
      (∀ ε > 0, ∃ η > 0, ∀ r ∈ Ico 0 η, ρ r ≤ ε) ∧
      ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, k (x t) < classTwoThreshold) →
        ∃ a, (a = w ∨ a = -w) ∧
          ∀ᵐ t ∂volume.restrict I, |v t - a| ≤ b ∧ |v t - a| ≤ ρ (k (x t)) ∧
            (k (x t) = 0 → v t = a)

variable [MeasurableSpace E] [BorelSpace E]
variable {μ : Bool → Measure E} {K : Set E} {k : E → ℝ} {u : Bool → E → ℝ}
variable {M C w b : ℝ}

section Graph

variable (hK : IsCompact K) (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
  (hub : ∀ s, ∀ᵐ x ∂μ s, u s x ∈ Icc (-C) C)
  (hk : Continuous k)
  (hdev : ∀ s, ∀ᵐ x ∂μ s, k x < classTwoThreshold →
    |u s x - (if s then w else -w)| ≤ b)
  (hzero : ∀ s, ∀ᵐ x ∂μ s, k x = 0 → u s x = if s then w else -w)
  (hsmall : ∀ ε > 0, ∃ η > 0, ∀ s, ∀ᵐ x ∂μ s,
    k x ∈ Ioo 0 (min η classTwoThreshold) → |u s x - (if s then w else -w)| ≤ ε)

include hK hμ hub hk hdev hzero hsmall

omit [NormedSpace ℝ E] [BorelSpace E] in
/-- Construct the class (ii) control graph by lifting the actual controls on
conull subsets of the two copies. Its closure and interval filling is compact
and closed, carries the original controls, and stays in the prescribed state
and control bounds. The raw graph records the deviation conditions used to
control both closure and interval filling. -/
theorem exists_classTwo_controlGraph :
    let d : E → ℝ := fun x ↦ classTwoThreshold - k x
    ∃ G : Set ((E × ℝ) × ℝ),
      G ⊆ signLiftStateSet d K ×ˢ Icc (-C) C ∧
      IsCompact (closure G) ∧ IsCompact (controlIntervalGraph (closure G)) ∧
      IsClosed (controlIntervalGraph (closure G)) ∧
      controlIntervalGraph (closure G) ⊆ signLiftStateSet d K ×ˢ Icc (-C) C ∧
      Prod.fst '' controlIntervalGraph (closure G) = closure (Prod.fst '' G) ∧
      (∀ s, ∀ᵐ x ∂μ s, (signLiftGraph d s x, u s x) ∈ G) ∧
      (∀ ⦃y v⦄, (y, v) ∈ G → k y.1 < classTwoThreshold → y.2 ≠ 0 →
        |v - (if 0 < y.2 then w else -w)| ≤ b) ∧
      (∀ ⦃y v⦄, (y, v) ∈ G → k y.1 = 0 → y.2 ≠ 0 →
        v = if 0 < y.2 then w else -w) ∧
      (∀ ε > 0, ∃ η > 0, ∀ ⦃y v⦄, (y, v) ∈ G →
        k y.1 ∈ Ioo 0 (min η classTwoThreshold) → y.2 ≠ 0 →
        |v - (if 0 < y.2 then w else -w)| ≤ ε) := by
  classical
  intro d
  have hε (n : ℕ) : 0 < (1 : ℝ) / (n + 1) :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  choose η hη hsmall' using fun n ↦ hsmall _ (hε n)
  let good (s : Bool) : Set E := {x | x ∈ K ∧ u s x ∈ Icc (-C) C ∧
    (k x < classTwoThreshold → |u s x - (if s then w else -w)| ≤ b) ∧
    (k x = 0 → u s x = if s then w else -w) ∧
    ∀ n : ℕ, k x ∈ Ioo 0 (min (η n) classTwoThreshold) →
      |u s x - (if s then w else -w)| ≤ 1 / (n + 1)}
  have hgood (s : Bool) : ∀ᵐ x ∂μ s, x ∈ good s := by
    filter_upwards [hμ s, hub s, hdev s, hzero s, ae_all_iff.mpr (fun n ↦ hsmall' n s)]
      with x hx hc hb hz hs
    exact ⟨hx, hc, hb, hz, hs⟩
  let G : Set ((E × ℝ) × ℝ) :=
    {p | ∃ s x, x ∈ good s ∧ p = (signLiftGraph d s x, u s x)}
  have hG : G ⊆ signLiftStateSet d K ×ˢ Icc (-C) C := by
    rintro _ ⟨s, x, hx, rfl⟩
    refine ⟨?_, hx.2.1⟩
    cases s
    · exact Or.inr (mem_image_of_mem _ hx.1)
    · exact Or.inl (mem_image_of_mem _ hx.1)
  have hK' := isCompact_signLiftStateSet (continuous_const.sub hk : Continuous d) hK
  have hcompact := isCompact_controlIntervalGraph_closure hK' hG
  have hsign (s : Bool) (x : E) (hx : k x < classTwoThreshold) :
      (if 0 < (signLiftGraph d s x).2 then w else -w) = if s then w else -w := by
    have hp : 0 < signLiftHeight (d x) := signLiftHeight_pos (sub_pos.mpr hx)
    cases s
    · simp only [signLiftGraph, signLift, Bool.false_eq_true, ite_false, neg_one_mul,
        ite_eq_right (neg_neg_of_pos hp).not_gt]
    · simp only [signLiftGraph, signLift, ite_true, one_mul, ite_eq_left hp]
  refine ⟨G, hG, (hK'.prod isCompact_Icc).closure_of_subset hG, hcompact,
    hcompact.isClosed, controlIntervalGraph_closure_subset hK' hG,
    fst_image_controlIntervalGraph_closure hK' hG,
    fun s ↦ (hgood s).mono (fun x hx ↦ ⟨s, x, hx, rfl⟩), ?_, ?_, ?_⟩
  · rintro _ _ ⟨s, x, hx, he⟩ hsep _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [hsign s x hsep]
    exact hx.2.2.1 hsep
  · rintro _ _ ⟨s, x, hx, he⟩ hz _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    change k x = 0 at hz
    have hsep : k x < classTwoThreshold := hz.symm ▸ classTwoThreshold_pos
    rw [hsign s x hsep]
    exact hx.2.2.2.1 hz
  · intro ε hε'
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε'
    refine ⟨η n, hη n, ?_⟩
    rintro _ _ ⟨s, x, hx, he⟩ hm _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [hsign s x (hm.2.trans_le (min_le_right _ _))]
    exact (hx.2.2.2.2 n hm).trans hn.le

end Graph

section Stationarity

variable [FiniteDimensional ℝ E] [∀ s, IsFiniteMeasure (μ s)]
variable {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} {Ω c δ : ℝ}
variable {phase velocity : E → ℝ × ℝ} {e : E → ℝ}

variable (hK : IsCompact K) (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
  (hu : ∀ s, AEMeasurable (u s) (μ s))
  (hub : ∀ s, ∀ᵐ x ∂μ s, u s x ∈ Icc (-C) C)
  (hk : ContDiff ℝ ∞ k) (hmag : ∀ x ∈ K, k x ∈ Icc 0 M) (hw : 0 < w)
  (hdev : ∀ s, ∀ᵐ x ∂μ s, k x < classTwoThreshold →
    |u s x - (if s then w else -w)| ≤ b)
  (hzero : ∀ s, ∀ᵐ x ∂μ s, k x = 0 → u s x = if s then w else -w)
  (hsmall : ∀ ε > 0, ∃ η > 0, ∀ s, ∀ᵐ x ∂μ s,
    k x ∈ Ioo 0 (min η classTwoThreshold) → |u s x - (if s then w else -w)| ≤ ε)
  (hA : Continuous (fun p : E × ℝ ↦ A p.1 p.2)) (he : Continuous e)
  (hq : ∀ x ∈ K, ∀ v ∈ Icc (-C) C, (A x v).2 = (2 * c + e x) * v)
  (hklaw : ∀ x ∈ K, ∀ v ∈ Icc (-C) C,
    fderiv ℝ k x (A x v).1 = ((δ + e x) * v) * k x)
  (hglobal : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
    (∫ x, fderiv ℝ f x (A x (u true x)).1 + (A x (u true x)).2 * f x ∂μ true) +
    (∫ x, fderiv ℝ f x (A x (u false x)).1 + (A x (u false x)).2 * f x ∂μ false) = 0)
  (hsep : ∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f →
    tsupport f ⊆ {x | k x < classTwoThreshold} →
    (∫ x, fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x ∂μ s) = 0)
  (hΩ : Ω ≠ 0) (hphase : Continuous phase) (hvelocity : Continuous velocity)
  (hcircle : ∀ x ∈ K, (phase x).1 ^ 2 + (phase x).2 ^ 2 = 1)
  (hcomponent : ∀ x ∈ K, ∀ v ∈ Icc (-C) C,
    velocity (A x v).1 = (-Ω * v * (phase x).2, Ω * v * (phase x).1))

include hK hμ hu hub hk hmag hw hdev hzero hsmall hA he hq hklaw hglobal hsep
  hΩ hphase hvelocity hcircle hcomponent

/-- Nonzero stationary mass selects an original class (ii) path. Its magnitude
satisfies the multiplicative law, and its action is the integral of the original
pressure-free rate with nonpositive upper linear growth in both orientations. -/
theorem exists_classTwo_path_of_sign_stationarity (hne : μ true + μ false ≠ 0) :
    ∃ (L : ℝ≥0) (x : ℝ → E) (J v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (x t, J t)) ∧ is_classTwoPath K k M C w b A x v ∧ J 0 = 0 ∧
      (∀ᵐ t, HasDerivAt J ((2 * c + e (x t)) * v t) t) ∧
      (∀ a b, IntervalIntegrable (fun t ↦ (2 * c + e (x t)) * v t) volume a b ∧
        J b - J a = ∫ t in a..b, (2 * c + e (x t)) * v t) ∧
      (∀ a b, k (x b) = k (x a) * Real.exp (∫ t in a..b, (δ + e (x t)) * v t)) ∧
      ((∀ t, 0 < k (x t)) ∨ (∀ t, k (x t) = 0)) ∧
      limsup (fun t ↦ (∫ s in 0..t, (2 * c + e (x s)) * v s) / t) atTop ≤ 0 ∧
      limsup (fun t ↦ (∫ s in 0..(-t), (2 * c + e (x s)) * v s) / t) atTop ≤ 0 := by
  let d : E → ℝ := fun x ↦ classTwoThreshold - k x
  have hd : ContDiff ℝ ∞ d := contDiff_const.sub hk
  let K' := signLiftStateSet d K
  have hK' : IsCompact K' := isCompact_signLiftStateSet hd.continuous hK
  have hbase : ∀ y ∈ K', y.1 ∈ K := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  have hcopies : ∀ y ∈ K', y.2 = signLiftHeight (d y.1) ∨ y.2 = -signLiftHeight (d y.1) := by
    rintro _ (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩)
    · exact Or.inl (by simp only [signLiftGraph, signLift, id_eq, ite_true, one_mul])
    · exact Or.inr (by simp only [signLiftGraph, signLift, id_eq, Bool.false_eq_true, ite_false,
        neg_one_mul])
  obtain ⟨G, hG, hclosure, hfilled, _, hbound, _, hallowed, hdevG, hzeroG, hsmallG⟩ :=
    exists_classTwo_controlGraph hK hμ hub hk.continuous hdev hzero hsmall
  change G ⊆ K' ×ˢ Icc (-C) C at hG
  change controlIntervalGraph (closure G) ⊆ K' ×ˢ Icc (-C) C at hbound
  have hallowed' (s : Bool) : ∀ᵐ x ∂μ s, u s x ∈ controlInterval (closure G) (signLiftGraph d s x) :=
    (hallowed s).mono fun _ h ↦ subset_controlIntervalGraph (subset_closure h)
  have hsep' (s : Bool) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
      (hs : tsupport f ⊆ {x | 0 < d x}) :
      (∫ x, fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x ∂μ s) = 0 :=
    hsep s f hf fun x hx ↦ sub_pos.mp (hs hx)
  obtain ⟨L, Y, J, v, hLip, hY, hv, hJ, _, _, hderiv, hint, hforward, hbackward⟩ :=
    exists_controlled_trajectory_of_sign_stationarity hK hμ hu hub hd hA hglobal hsep'
      hclosure hallowed' hΩ hphase hvelocity
      (fun y v h ↦ hcircle y.1 (hbase y (hbound (a := (y, v)) h).1))
      (fun y v h ↦
        have hb := hbound (a := (y, v)) h
        hcomponent y.1 (hbase y hb.1) v hb.2) hne
  have hYcont : Continuous Y := (LipschitzWith.prod_fst.comp hLip).continuous
  have hgraph : ∀ᵐ t, (Y t, v t) ∈ controlIntervalGraph (closure G) :=
    hderiv.mono fun _ ht ↦ ht.1
  have hode : ∀ᵐ t, HasDerivAt (fun s ↦ (Y s, J s))
      (liftControlField d signLiftHeight A (Y t) (v t)) t :=
    hderiv.mono fun _ ht ↦ ht.2.1.prodMk ht.2.2
  obtain ⟨hrange, hvbound, ρ, hρmono, hρnonneg, hρzero, hρsmall, hsign, _⟩ :=
    classTwo_of_signLift_path classTwoThreshold_pos hw hYcont hk.continuous hK' hG
      hcopies (fun y hy ↦ hmag y.1 (hbase y hy)) hzeroG hdevG hsmallG hgraph
  have hX : LipschitzWith L (fun t ↦ (Y t).1) := by
    simpa only [one_mul, Function.comp_def] using
      LipschitzWith.prod_fst.comp (LipschitzWith.prod_fst.comp hLip)
  have hJLip : LipschitzWith L J := by
    simpa only [one_mul, Function.comp_def] using LipschitzWith.prod_snd.comp hLip
  have hP : LipschitzWith L (fun t ↦ ((Y t).1, J t)) := by
    simpa only [max_self] using hX.prodMk hJLip
  have hpath : is_classTwoPath K k M C w b A (fun t ↦ (Y t).1) v := by
    refine ⟨fun t ht ↦ hbase (Y t) (hY ht), hrange, hv,
      fun _ _ ↦ hX.lipschitzOnWith.absolutelyContinuousOnInterval, hvbound,
      (ae_hasDerivAt_of_liftControlField hode).mono (fun _ ht ↦ ht.1),
      ρ, hρmono, hρnonneg, hρzero, hρsmall, ?_⟩
    intro I hI hsepI
    obtain ⟨a, ha, _, hdevI⟩ := hsign I hI hsepI
    exact ⟨a, ha, hdevI⟩
  have hq' (p : (E × ℝ) × ℝ) (hp : p ∈ controlIntervalGraph (closure G)) :
      (A p.1.1 p.2).2 = (2 * c + e p.1.1) * p.2 :=
    hq p.1.1 (hbase p.1 (hbound hp).1) p.2 (hbound hp).2
  obtain ⟨hJderiv, hJint⟩ :=
    action_eq_intervalIntegral_pressureFree_of_signLift_path hLip hgraph hq' hode
  obtain ⟨hexp, hdichotomy⟩ :=
    magnitude_eq_mul_exp_and_pos_or_zero_of_signLift_path (f := fun x ↦ δ + e x)
      (hk.of_le (by simp)) (continuous_const.add he) hfilled hLip hv hgraph
      (fun p hp ↦ (hmag p.1.1 (hbase p.1 (hbound hp).1)).1)
      (fun p hp ↦ hklaw p.1.1 (hbase p.1 (hbound hp).1) p.2 (hbound hp).2) hode
  have hrate : (fun t ↦ (liftControlField d signLiftHeight A (Y t) (v t)).2) =ᵐ[volume]
      fun t ↦ (2 * c + e (Y t).1) * v t :=
    hgraph.mono fun t ht ↦ by
      change (liftControlField d signLiftHeight A (Y t) (v t)).2 =
        (2 * c + e (Y t).1) * v t
      rw [liftControlField_apply]
      exact hq' (Y t, v t) ht
  have hintegral (a b : ℝ) :
      (∫ t in a..b, (liftControlField d signLiftHeight A (Y t) (v t)).2) =
        ∫ t in a..b, (2 * c + e (Y t).1) * v t :=
    intervalIntegral.integral_congr_ae (hrate.mono (fun _ ht _ ↦ ht))
  refine ⟨L, (fun t ↦ (Y t).1), J, v, hP, hpath, hJ, hJderiv,
    fun a b ↦ ⟨(hint a b).1.congr_ae (ae_restrict_of_ae hrate), hJint a b⟩,
    hexp, hdichotomy, ?_, ?_⟩
  · simpa only [hintegral] using hforward
  · simpa only [hintegral] using hbackward

/-- Positive upper action growth at one end of each original admissible class (ii)
path rules out both stationary measures. The action in the growth condition uses
the original coefficient and the original control. -/
theorem measures_eq_zero_of_classTwo_sign_stationarity
    (hgrowth : ∀ (x : ℝ → E) (v : ℝ → ℝ), is_classTwoPath K k M C w b A x v →
      0 < limsup (fun t ↦ (∫ s in 0..t, (2 * c + e (x s)) * v s) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (2 * c + e (x s)) * v s) / t) atTop) :
    μ true = 0 ∧ μ false = 0 := by
  have hsum : μ true + μ false = 0 := by
    by_contra hne
    obtain ⟨_, x, _, v, _, hpath, _, _, _, _, _, hforward, hbackward⟩ :=
      exists_classTwo_path_of_sign_stationarity hK hμ hu hub hk hmag hw hdev hzero hsmall
        hA he hq hklaw hglobal hsep hΩ hphase hvelocity hcircle hcomponent hne
    exact (hgrowth x v hpath).elim (not_lt_of_ge hforward) (not_lt_of_ge hbackward)
  exact ⟨le_antisymm ((Measure.le_add_right le_rfl).trans_eq hsum) (μ true).zero_le,
    le_antisymm ((Measure.le_add_left le_rfl).trans_eq hsum) (μ false).zero_le⟩

end Stationarity

end NLW
