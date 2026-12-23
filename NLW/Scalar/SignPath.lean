module

public import NLW.Scalar.LiftControlField
public import NLW.Scalar.ControlModulus
public import NLW.Scalar.CopySign
public import NLW.Scalar.MagnitudeDichotomy
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Projection of complete sign-lifted trajectories

The height argument is shifted above the join in class (i) and below the join
in class (ii). The same measurable control governs the projected velocity and
the rate of the action.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : ℝ → E × ℝ} {J v : ℝ → ℝ} {k d : E → ℝ}
variable {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} {L : ℝ≥0}

/-- Project the lifted differential equation onto the base and the action. -/
theorem ae_hasDerivAt_of_liftControlField
    (hode : ∀ᵐ t, HasDerivAt (fun s ↦ (Y s, J s))
      (liftControlField d signLiftHeight A (Y t) (v t)) t) :
    ∀ᵐ t, HasDerivAt (fun s ↦ (Y s).1) (A (Y t).1 (v t)).1 t ∧
      HasDerivAt J (A (Y t).1 (v t)).2 t := by
  filter_upwards [hode] with t ht
  rw [liftControlField_apply] at ht
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst, Prod.snd] using
    And.intro ht.hasFDerivAt.fst.fst.hasDerivAt ht.hasFDerivAt.snd.hasDerivAt

/-- The Lipschitz bound on the lifted path bounds the actual base velocity and rate.
Both functions are measurable for a measurable control and a jointly continuous field.
The action increment equals the oriented integral of the original rate. -/
theorem project_liftControlField_path [MeasurableSpace E] [BorelSpace E]
    (hLip : LipschitzWith L (fun s ↦ (Y s, J s)))
    (hv : Measurable v) (hA : Continuous (fun p : E × ℝ ↦ A p.1 p.2))
    (hode : ∀ᵐ t, HasDerivAt (fun s ↦ (Y s, J s))
      (liftControlField d signLiftHeight A (Y t) (v t)) t) :
    LipschitzWith L (fun s ↦ (Y s).1) ∧
      Measurable (fun t ↦ (A (Y t).1 (v t)).1) ∧
      Measurable (fun t ↦ (A (Y t).1 (v t)).2) ∧
      (∀ᵐ t, ‖(A (Y t).1 (v t)).1‖ ≤ L ∧ ‖(A (Y t).1 (v t)).2‖ ≤ L) ∧
      (∀ᵐ t, HasDerivAt (fun s ↦ (Y s).1) (A (Y t).1 (v t)).1 t ∧
        HasDerivAt J (A (Y t).1 (v t)).2 t) ∧
      ∀ a b, J b - J a = ∫ t in a..b, (A (Y t).1 (v t)).2 := by
  have hX : LipschitzWith L (fun s ↦ (Y s).1) := by
    simpa only [one_mul, Function.comp_def] using LipschitzWith.prod_fst.comp (LipschitzWith.prod_fst.comp hLip)
  have hJ : LipschitzWith L J := by
    simpa only [one_mul, Function.comp_def] using LipschitzWith.prod_snd.comp hLip
  have hm : Measurable (fun t ↦ A (Y t).1 (v t)) :=
    (hA.comp ((hX.continuous.comp continuous_fst).prodMk continuous_snd)).measurable.comp
      (measurable_id.prodMk hv)
  have hd := ae_hasDerivAt_of_liftControlField hode
  refine ⟨hX, hm.fst, hm.snd, ?_, hd, ?_⟩
  · filter_upwards [hd] with t ht
    exact ⟨ht.1.deriv ▸ norm_deriv_le_of_lipschitz hX,
      ht.2.deriv ▸ norm_deriv_le_of_lipschitz hJ⟩
  · intro a b
    calc
      J b - J a =
          ∫ t in a..b, deriv J t :=
        (hJ.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub).symm
      _ = ∫ t in a..b, (A (Y t).1 (v t)).2 :=
        intervalIntegral.integral_congr_ae (hd.mono fun _ ht _ ↦ ht.2.deriv)

/-- A specified original rate is preserved by lifting, pointwise in state and control.
This applies to both the normalized rate `c' * v` and the pressure-free rate
`(2 * c + e x) * v`. -/
theorem liftControlField_rate_eq {q : E → ℝ → ℝ}
    (hq : ∀ x u, (A x u).2 = q x u) (y : E × ℝ) (u : ℝ) :
    (liftControlField d signLiftHeight A y u).2 = q y.1 u := by
  rw [liftControlField_apply, hq]

omit [NormedSpace ℝ E] in
/-- A continuous path with almost-everywhere membership in a state-control graph
stays in any closed set containing the graph's state projection. -/
theorem mapsTo_of_ae_mem_stateControlGraph {S : Set ((E × ℝ) × ℝ)} {K : Set (E × ℝ)}
    (hY : Continuous Y) (hK : IsClosed K) (hS : S ⊆ K ×ˢ (univ : Set ℝ))
    (hv : ∀ᵐ t, (Y t, v t) ∈ S) : MapsTo Y univ K := by
  have he : Y ⁻¹' K =ᵐ[volume] univ :=
    hv.mono fun _ ht ↦ iff_true_intro (hS ht).1
  have hu := ((hK.preimage hY).ae_eq_univ_iff_eq (μ := volume)).mp he
  intro t ht
  change t ∈ Y ⁻¹' K
  rwa [hu]

omit [NormedSpace ℝ E] in
/-- A graph carried by the two canonical height graphs forces the copy equation at
every time, including exceptional times of the differential equation. -/
theorem signLift_eq_or_eq_neg_of_ae_mem_graph {S : Set ((E × ℝ) × ℝ)}
    (hY : Continuous Y) (hd : Continuous d)
    (hS : ∀ p ∈ S, p.1.2 = signLiftHeight (d p.1.1) ∨
      p.1.2 = -signLiftHeight (d p.1.1))
    (hv : ∀ᵐ t, (Y t, v t) ∈ S) :
    ∀ t, (Y t).2 = signLiftHeight (d (Y t).1) ∨
      (Y t).2 = -signLiftHeight (d (Y t).1) := by
  let K : Set (E × ℝ) := {y | y.2 = signLiftHeight (d y.1)} ∪
    {y | y.2 = -signLiftHeight (d y.1)}
  have hg := contDiff_signLiftHeight.continuous.comp (hd.comp (continuous_fst : Continuous (Prod.fst : E × ℝ → E)))
  have hK : IsClosed K :=
    (isClosed_eq continuous_snd hg).union (isClosed_eq continuous_snd hg.neg)
  exact fun t ↦ mapsTo_of_ae_mem_stateControlGraph hY hK
    (fun p hp ↦ ⟨hS p hp, mem_univ _⟩) hv (mem_univ t)

omit [NormedSpace ℝ E] in
/-- On every connected set of separated times, the canonical height has one exact
sign. No sign choice along the path is needed as input. -/
theorem signLift_eqOn_or_eqOn_neg {S : Set ((E × ℝ) × ℝ)} {I : Set ℝ}
    (hY : Continuous Y) (hd : Continuous d)
    (hS : ∀ p ∈ S, p.1.2 = signLiftHeight (d p.1.1) ∨
      p.1.2 = -signLiftHeight (d p.1.1))
    (hv : ∀ᵐ t, (Y t, v t) ∈ S) (hI : IsPreconnected I)
    (hsep : ∀ t ∈ I, 0 < d (Y t).1) :
    EqOn (fun t ↦ (Y t).2) (fun t ↦ signLiftHeight (d (Y t).1)) I ∨
      EqOn (fun t ↦ (Y t).2) (fun t ↦ -signLiftHeight (d (Y t).1)) I :=
  copy_eq_on_or_eq_on_neg (R := Ioi 0) hI hY.snd.continuousOn hsep
    (fun _ hr ↦ signLiftHeight_pos hr)
    (fun t _ ↦ signLift_eq_or_eq_neg_of_ae_mem_graph hY hd hS hv t)

omit [NormedSpace ℝ E] in
/-- Class (i) projection retains the magnitude range and global control bound.
On each separated interval the exact height and control have the same fixed sign. -/
theorem classOne_of_signLift_path {K : Set (E × ℝ)} {M C Cp : ℝ}
    (hY : Continuous Y) (hk : Continuous k) (hK : IsCompact K)
    (hcarried : ∀ y ∈ K, y.2 = signLiftHeight (k y.1 - M) ∨
      y.2 = -signLiftHeight (k y.1 - M))
    (hmag : ∀ y ∈ K, k y.1 ∈ Icc 1 Cp)
    (hv : ∀ᵐ t, v t ∈ controlInterval
      (closure (classOneControlGraph K (k ∘ Prod.fst) Prod.snd M C)) (Y t)) :
    (∀ t, k (Y t).1 ∈ Icc 1 Cp) ∧ (∀ᵐ t, |v t| ≤ C) ∧
      ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, M < k (Y t).1) →
        (EqOn (fun t ↦ (Y t).2) (fun t ↦ signLiftHeight (k (Y t).1 - M)) I ∧
          ∀ᵐ t ∂volume.restrict I, v t = 1) ∨
        (EqOn (fun t ↦ (Y t).2) (fun t ↦ -signLiftHeight (k (Y t).1 - M)) I ∧
          ∀ᵐ t ∂volume.restrict I, v t = -1) := by
  have hgraph : ∀ᵐ t, (Y t, v t) ∈ classOneControlGraph K (k ∘ Prod.fst) Prod.snd M C := by
    change ∀ᵐ t, (Y t, v t) ∈ controlIntervalGraph
      (closure (classOneControlGraph K (k ∘ Prod.fst) Prod.snd M C)) at hv
    rwa [controlIntervalGraph_closure_classOneControlGraph hK
      (hk.comp continuous_fst) continuous_snd] at hv
  have hstate := mapsTo_of_ae_mem_stateControlGraph
    (S := classOneControlGraph K (k ∘ Prod.fst) Prod.snd M C) hY hK.isClosed
    (fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩) hgraph
  have hcopy := signLift_eq_or_eq_neg_of_ae_mem_graph
    (S := classOneControlGraph K (k ∘ Prod.fst) Prod.snd M C) (d := fun x ↦ k x - M)
    hY (hk.sub continuous_const) (fun p hp ↦ hcarried p.1 hp.1.1) hgraph
  refine ⟨fun t ↦ hmag _ (hstate (mem_univ t)),
    hgraph.mono (fun _ ht ↦ abs_le.mpr ht.1.2), ?_⟩
  intro I hI hsep
  have hpos (r : ℝ) (hr : r ∈ Ioi M) : 0 < signLiftHeight (r - M) :=
    signLiftHeight_pos (sub_pos.mpr hr)
  have hn (t : ℝ) (ht : M < k (Y t).1) : (Y t).2 ≠ 0 := by
    rcases hcopy t with he | he
    · rw [he]
      exact (hpos _ ht).ne'
    · rw [he]
      exact (neg_neg_of_pos (hpos _ ht)).ne
  have hcontrol := ae_eq_signed_one_of_ae_mem_classOneControlGraph
    (hk.comp continuous_fst) hn hY hgraph
  have hsmall : MapsTo (fun t ↦ k (Y t).1) I (Ioi M) := hsep
  have hctl := ae_restrict_of_ae_restrict_of_subset hsmall hcontrol
  rcases copy_eq_on_or_eq_on_neg (g := fun r ↦ signLiftHeight (r - M))
      hI hY.snd.continuousOn hsmall hpos (fun t _ ↦ hcopy t) with hplus | hminus
  · refine Or.inl ⟨hplus, ?_⟩
    filter_upwards [hctl, ae_restrict_mem (μ := volume) hI.measurableSet] with t ht hm
    have he := hplus hm
    change (Y t).2 = signLiftHeight (k (Y t).1 - M) at he
    rw [ht, he, ite_eq_left (hpos _ (hsep t hm))]
  · refine Or.inr ⟨hminus, ?_⟩
    filter_upwards [hctl, ae_restrict_mem (μ := volume) hI.measurableSet] with t ht hm
    have he := hminus hm
    change (Y t).2 = -signLiftHeight (k (Y t).1 - M) at he
    rw [ht, he, ite_eq_right (neg_neg_of_pos (hpos _ (hsep t hm))).not_gt]

omit [NormedSpace ℝ E] in
/-- The filled class (ii) graph forces the original magnitude and control bounds,
one fixed signed center on each separated interval, and a common modulus of
deviation. If magnitude tends to zero, the control approaches a fixed center on
the forward tail in the almost-everywhere sense. -/
theorem classTwo_of_signLift_path {S : Set ((E × ℝ) × ℝ)} {K : Set (E × ℝ)}
    {ks M C w b : ℝ} (hks : 0 < ks) (hw : 0 < w)
    (hY : Continuous Y) (hk : Continuous k) (hK : IsCompact K)
    (hS : S ⊆ K ×ˢ Icc (-C) C)
    (hcarried : ∀ y ∈ K, y.2 = signLiftHeight (ks - k y.1) ∨
      y.2 = -signLiftHeight (ks - k y.1))
    (hmag : ∀ y ∈ K, k y.1 ∈ Icc 0 M)
    (hzero : ∀ ⦃y u⦄, (y, u) ∈ S → k y.1 = 0 → y.2 ≠ 0 →
      u = if 0 < y.2 then w else -w)
    (hdev : ∀ ⦃y u⦄, (y, u) ∈ S → k y.1 < ks → y.2 ≠ 0 →
      |u - (if 0 < y.2 then w else -w)| ≤ b)
    (hsmall : ∀ ε > 0, ∃ η > 0, ∀ ⦃y u⦄, (y, u) ∈ S →
      k y.1 ∈ Ioo 0 (min η ks) → y.2 ≠ 0 → |u - (if 0 < y.2 then w else -w)| ≤ ε)
    (hv : ∀ᵐ t, v t ∈ controlInterval (closure S) (Y t)) :
    (∀ t, k (Y t).1 ∈ Icc 0 M) ∧ (∀ᵐ t, |v t| ≤ C) ∧
      ∃ ρ : ℝ → ℝ, Monotone ρ ∧ (∀ r, 0 ≤ ρ r) ∧ ρ 0 = 0 ∧
        (∀ ε > 0, ∃ η > 0, ∀ r ∈ Ico 0 η, ρ r ≤ ε) ∧
        (∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, k (Y t).1 < ks) →
          ∃ a, (a = w ∨ a = -w) ∧
            EqOn (fun t ↦ (Y t).2)
              (fun t ↦ (if a = w then 1 else -1) * signLiftHeight (ks - k (Y t).1)) I ∧
            ∀ᵐ t ∂volume.restrict I, |v t - a| ≤ b ∧ |v t - a| ≤ ρ (k (Y t).1) ∧
              (k (Y t).1 = 0 → v t = a)) ∧
        (Tendsto (fun t ↦ k (Y t).1) atTop (𝓝 0) →
          ∃ a, (a = w ∨ a = -w) ∧
            (∀ ε > 0, ∃ T, ∀ᵐ t ∂volume.restrict (Ici T), |v t - a| ≤ ε) ∧
            ∃ T, ∀ᵐ t ∂volume.restrict (Ici T), 0 < a * v t) := by
  have hfilled := controlIntervalGraph_closure_subset hK hS
  have hgraph : ∀ᵐ t, (Y t, v t) ∈ K ×ˢ Icc (-C) C := hv.mono fun _ ht ↦ hfilled ht
  have hstate := mapsTo_of_ae_mem_stateControlGraph hY hK.isClosed
    (S := K ×ˢ Icc (-C) C) (fun _ hp ↦ ⟨hp.1, mem_univ _⟩) hgraph
  have hrange : ∀ t, k (Y t).1 ∈ Icc 0 M := fun t ↦ hmag _ (hstate (mem_univ t))
  have hk' : Continuous (k ∘ (Prod.fst : E × ℝ → E)) := hk.comp continuous_fst
  have hcopy (t : ℝ) := hcarried _ (hstate (mem_univ t))
  have hpos (r : ℝ) (hr : r ∈ Ico 0 ks) : 0 < signLiftHeight (ks - r) :=
    signLiftHeight_pos (sub_pos.mpr hr.2)
  obtain ⟨ρ, hρmono, hρnonneg, hρzero, hρsmall, hρ⟩ :=
    exists_control_modulus_of_controlInterval_closure (S := S) hk' continuous_snd
      (fun _ _ hp ↦ abs_le.mpr (hS hp).2) (fun _ _ hp ↦ (hmag _ (hS hp).1).1)
      hzero hsmall
  have hcontrols : ∀ᵐ t ∂volume.restrict ((k ∘ Prod.fst ∘ Y) ⁻¹' Ico 0 ks),
      |v t - (if 0 < (Y t).2 then w else -w)| ≤ b ∧
      |v t - (if 0 < (Y t).2 then w else -w)| ≤ ρ (k (Y t).1) ∧
        (k (Y t).1 = 0 → v t = if 0 < (Y t).2 then w else -w) := by
    filter_upwards [ae_restrict_of_ae hv,
      ae_restrict_mem ((hk'.comp hY).measurable measurableSet_Ico)] with t ht hm
    change k (Y t).1 ∈ Ico 0 ks at hm
    have hn : (Y t).2 ≠ 0 := by
      rcases hcopy t with h | h
      · rw [h]
        exact (hpos _ hm).ne'
      · rw [h]
        exact (neg_neg_of_pos (hpos _ hm)).ne
    exact ⟨signed_abs_sub_le_of_mem_controlInterval_closure hk' continuous_snd
      hdev hm.2 hn ht, hρ ht hm hn⟩
  refine ⟨hrange, hgraph.mono (fun _ ht ↦ abs_le.mpr ht.2),
    ρ, hρmono, hρnonneg, hρzero, hρsmall, ?_, ?_⟩
  · intro I hI hsep
    have hmap : MapsTo (fun t ↦ k (Y t).1) I (Ico 0 ks) :=
      fun t ht ↦ ⟨(hrange t).1, hsep t ht⟩
    have hctl := ae_restrict_of_ae_restrict_of_subset hmap hcontrols
    rcases copy_eq_on_or_eq_on_neg (g := fun r ↦ signLiftHeight (ks - r))
      hI hY.snd.continuousOn hmap hpos (fun t _ ↦ hcopy t) with hp | hn
    · refine ⟨w, Or.inl rfl, ?_, ?_⟩
      · simpa only [ite_true, one_mul] using hp
      · filter_upwards [hctl, ae_restrict_mem (μ := volume) hI.measurableSet] with t ht hm
        have he : (Y t).2 = signLiftHeight (ks - k (Y t).1) := hp hm
        simpa only [he, ite_eq_left (hpos _ (hmap hm))] using ht
    · have hne : -w ≠ w := ((neg_neg_of_pos hw).trans hw).ne
      refine ⟨-w, Or.inr rfl, ?_, ?_⟩
      · simpa only [ite_eq_right hne, neg_one_mul] using hn
      · filter_upwards [hctl, ae_restrict_mem (μ := volume) hI.measurableSet] with t ht hm
        have he : (Y t).2 = -signLiftHeight (ks - k (Y t).1) := hn hm
        simpa only [he, ite_eq_right (neg_neg_of_pos (hpos _ (hmap hm))).not_gt] using ht
  · intro hlim
    obtain ⟨a, ha, _, hclose, hsign⟩ :=
      ae_tail_control_of_copy_tendsto_zero (g := fun r ↦ signLiftHeight (ks - r))
        hks hw hlim (.of_forall fun t ↦ (hrange t).1)
        hY.snd hpos (fun t _ ↦ hcopy t) hρsmall (hcontrols.mono fun _ ht ↦ ht.2)
    exact ⟨a, ha, hclose, hsign⟩

/-- If the original rate is a pressure-free coefficient times the control on the
allowed graph, the action has precisely that derivative and oriented integral.
Use the constant coefficient `c'` in class (i) or `2 * c + e x` in class (ii). -/
theorem action_eq_intervalIntegral_of_signLift_path
    {S : Set ((E × ℝ) × ℝ)} {q : E → ℝ}
    (hLip : LipschitzWith L (fun s ↦ (Y s, J s)))
    (hv : ∀ᵐ t, (Y t, v t) ∈ S)
    (hq : ∀ p ∈ S, (A p.1.1 p.2).2 = q p.1.1 * p.2)
    (hode : ∀ᵐ t, HasDerivAt (fun s ↦ (Y s, J s))
      (liftControlField d signLiftHeight A (Y t) (v t)) t) :
    (∀ᵐ t, HasDerivAt J (q (Y t).1 * v t) t) ∧
      ∀ a b, J b - J a = ∫ t in a..b, q (Y t).1 * v t := by
  have hJ : LipschitzWith L J := by
    simpa only [one_mul, Function.comp_def] using LipschitzWith.prod_snd.comp hLip
  have hd : ∀ᵐ t, HasDerivAt J (q (Y t).1 * v t) t := by
    filter_upwards [hv, ae_hasDerivAt_of_liftControlField hode] with t ht hderiv
    exact hq _ ht ▸ hderiv.2
  refine ⟨hd, fun a b ↦ ?_⟩
  rw [← hJ.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub]
  exact intervalIntegral.integral_congr_ae (hd.mono fun _ ht _ ↦ ht.deriv)

/-- The class (ii) action has the original pressure-free rate
`(2 * c + e x) * v` and its oriented primitive. -/
theorem action_eq_intervalIntegral_pressureFree_of_signLift_path
    {S : Set ((E × ℝ) × ℝ)} {c : ℝ} {e : E → ℝ}
    (hLip : LipschitzWith L (fun s ↦ (Y s, J s)))
    (hv : ∀ᵐ t, (Y t, v t) ∈ S)
    (hq : ∀ p ∈ S, (A p.1.1 p.2).2 = (2 * c + e p.1.1) * p.2)
    (hode : ∀ᵐ t, HasDerivAt (fun s ↦ (Y s, J s))
      (liftControlField d signLiftHeight A (Y t) (v t)) t) :
    (∀ᵐ t, HasDerivAt J ((2 * c + e (Y t).1) * v t) t) ∧
      ∀ a b, J b - J a = ∫ t in a..b, (2 * c + e (Y t).1) * v t :=
  action_eq_intervalIntegral_of_signLift_path (q := fun x ↦ 2 * c + e x) hLip hv hq hode

/-- The scalar magnitude law on a compact allowed graph integrates to the
exponential formula, so a nonnegative magnitude is positive for all times or
identically zero. The rate factor is locally integrable by compactness and
measurability of the actual control. -/
theorem magnitude_eq_mul_exp_and_pos_or_zero_of_signLift_path
    {S : Set ((E × ℝ) × ℝ)} {f : E → ℝ}
    (hk : ContDiff ℝ 1 k) (hf : Continuous f) (hS : IsCompact S)
    (hLip : LipschitzWith L (fun s ↦ (Y s, J s)))
    (hv : Measurable v) (hgraph : ∀ᵐ t, (Y t, v t) ∈ S)
    (hmag : ∀ p ∈ S, 0 ≤ k p.1.1)
    (hlaw : ∀ p ∈ S, fderiv ℝ k p.1.1 (A p.1.1 p.2).1 =
      (f p.1.1 * p.2) * k p.1.1)
    (hode : ∀ᵐ t, HasDerivAt (fun s ↦ (Y s, J s))
      (liftControlField d signLiftHeight A (Y t) (v t)) t) :
    (∀ a b, k (Y b).1 = k (Y a).1 * Real.exp (∫ t in a..b, f (Y t).1 * v t)) ∧
      ((∀ t, 0 < k (Y t).1) ∨ (∀ t, k (Y t).1 = 0)) := by
  have hX : LipschitzWith L (fun s ↦ (Y s).1) := by
    simpa only [one_mul, Function.comp_def] using
      LipschitzWith.prod_fst.comp (LipschitzWith.prod_fst.comp hLip)
  have hm : ∀ a b, AbsolutelyContinuousOnInterval (fun s ↦ k (Y s).1) a b := by
    intro a b
    obtain ⟨B, hB⟩ := hk.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_uIcc.image hX.continuous : IsCompact ((fun s ↦ (Y s).1) '' uIcc a b))
    exact hB.comp_absolutelyContinuousOnInterval (mapsTo_image _ _)
      hX.lipschitzOnWith.absolutelyContinuousOnInterval
  have hcoef : Continuous (fun p : (E × ℝ) × ℝ ↦ f p.1.1 * p.2) :=
    (hf.comp (continuous_fst.comp continuous_fst)).mul continuous_snd
  obtain ⟨B, hB⟩ := (hS.image hcoef).isBounded.exists_norm_le
  have hi : LocallyIntegrable (fun t ↦ f (Y t).1 * v t) volume :=
    (locallyIntegrable_const (μ := volume) B).mono
      (((hf.comp hX.continuous).measurable.mul hv).aestronglyMeasurable)
      (hgraph.mono fun t ht ↦ (hB _ (mem_image_of_mem _ ht)).trans (le_abs_self B))
  have hd : ∀ᵐ t, deriv (fun s ↦ k (Y s).1) t = (f (Y t).1 * v t) * k (Y t).1 := by
    filter_upwards [ae_hasDerivAt_of_liftControlField hode, hgraph] with t ht hmem
    rw [← hlaw _ hmem]
    exact ((hk.differentiable one_ne_zero (Y t).1).hasFDerivAt.comp_hasDerivAt t ht.1).deriv
  have hn : 0 ≤ k (Y 0).1 := by
    have hY := (LipschitzWith.prod_fst.comp hLip).continuous
    have hK : IsClosed {y : E × ℝ | 0 ≤ k y.1} :=
      isClosed_le continuous_const (hk.continuous.comp continuous_fst)
    exact mapsTo_of_ae_mem_stateControlGraph hY hK
      (fun p hp ↦ ⟨hmag p hp, mem_univ _⟩) hgraph (mem_univ 0)
  refine ⟨eq_mul_exp_intervalIntegral_of_ae_deriv_eq_mul hm hi hd, ?_⟩
  rcases magnitude_pos_or_eq_zero hm hi hd hn with hp | hz
  · exact Or.inl hp
  · exact Or.inr fun t ↦ congrFun hz t

end NLW
