module

public import NLW.Acoustic.VanishCloseReadoutTests

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Jets of compositions along a filter

Appendix B.4. Symbols with a metric in the magnitude slots are compositions of a test with the
coordinates of the carrier. When the inner jets converge along a filter, so do the jets of the
compositions. The outer functions may depend on the fast angle, and only their jets up to a finite
order are used.

* `isLittleO_lowPre_jet_comp`, `isBigO_lowPre_jet_comp`: differences and bounds of the jets of a
  composition.
* `continuous_lowPre_family_jet_comp`: joint continuity of the jets of a family composed with a
  smooth map.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped ContDiff Topology

namespace NLW

variable {A E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Filter A}

/-- Jets of compositions differ by a vanishing amount if the outer and the inner jets do. -/
theorem isLittleO_lowPre_jet_comp {Q₁ Q₂ : A → G → V} {f₁ f₂ : A → E → G} {e₁ e₂ : A → E} {m j : ℕ}
    (hj : j ≤ m) (hQ₁ : ∀ a, ContDiffAt ℝ m (Q₁ a) (f₁ a (e₁ a)))
    (hQ₂ : ∀ a, ContDiffAt ℝ m (Q₂ a) (f₂ a (e₂ a)))
    (hf₁ : ∀ a, ContDiffAt ℝ m (f₁ a) (e₁ a)) (hf₂ : ∀ a, ContDiffAt ℝ m (f₂ a) (e₂ a))
    (hQb : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (Q₂ a) (f₂ a (e₂ a))) =O[L] fun _ ↦ (1 : ℝ))
    (hQd : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (Q₁ a) (f₁ a (e₁ a)) -
      iteratedFDeriv ℝ k (Q₂ a) (f₂ a (e₂ a))) =o[L] fun _ ↦ (1 : ℝ))
    (hfb : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (f₂ a) (e₂ a)) =O[L] fun _ ↦ (1 : ℝ))
    (hfd : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (f₁ a) (e₁ a) -
      iteratedFDeriv ℝ k (f₂ a) (e₂ a)) =o[L] fun _ ↦ (1 : ℝ)) :
    (fun a ↦ iteratedFDeriv ℝ j (Q₁ a ∘ f₁ a) (e₁ a) -
      iteratedFDeriv ℝ j (Q₂ a ∘ f₂ a) (e₂ a)) =o[L] fun _ ↦ (1 : ℝ) := by
  have hQb₁ (k : ℕ) (hk : k ≤ m) :
      (fun a ↦ iteratedFDeriv ℝ k (Q₁ a) (f₁ a (e₁ a))) =O[L] fun _ ↦ (1 : ℝ) :=
    ((hQd k hk).isBigO.add (hQb k hk)).congr_left fun _ ↦ sub_add_cancel _ _
  have hfb₁ (k : ℕ) (hk : k ≤ m) :
      (fun a ↦ iteratedFDeriv ℝ k (f₁ a) (e₁ a)) =O[L] fun _ ↦ (1 : ℝ) :=
    ((hfd k hk).isBigO.add (hfb k hk)).congr_left fun _ ↦ sub_add_cancel _ _
  have h := FormalMultilinearSeries.taylorComp_sub_taylorComp_isLittleO (l := L) (n := j)
    (p₁ := fun a ↦ ftaylorSeries ℝ (Q₁ a) (f₁ a (e₁ a)))
    (p₂ := fun a ↦ ftaylorSeries ℝ (Q₂ a) (f₂ a (e₂ a)))
    (q₁ := fun a ↦ ftaylorSeries ℝ (f₁ a) (e₁ a)) (q₂ := fun a ↦ ftaylorSeries ℝ (f₂ a) (e₂ a))
    (f := fun _ ↦ (1 : ℝ))
    (fun k hk ↦ (isBigO_one_iff ℝ).mp (hQb₁ k (hk.trans hj))) (fun k hk ↦ hQd k (hk.trans hj))
    (fun k hk ↦ (isBigO_one_iff ℝ).mp (hfb₁ k (hk.trans hj)))
    (fun k hk ↦ (isBigO_one_iff ℝ).mp (hfb k (hk.trans hj))) (fun k hk ↦ hfd k (hk.trans hj))
  have hjm : (j : ℕ∞ω) ≤ m := by exact_mod_cast hj
  refine h.congr_left fun a ↦ ?_
  rw [iteratedFDeriv_comp (hQ₁ a) (hf₁ a) hjm, iteratedFDeriv_comp (hQ₂ a) (hf₂ a) hjm]

/-- Bounded outer and inner jets give bounded jets of the compositions. -/
theorem isBigO_lowPre_jet_comp {Q : A → G → V} {f : A → E → G} {e : A → E} {m j : ℕ} (hj : j ≤ m)
    (hQ : ∀ a, ContDiffAt ℝ m (Q a) (f a (e a))) (hf : ∀ a, ContDiffAt ℝ m (f a) (e a))
    (hQb : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (Q a) (f a (e a))) =O[L] fun _ ↦ (1 : ℝ))
    (hfb : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (f a) (e a)) =O[L] fun _ ↦ (1 : ℝ)) :
    (fun a ↦ iteratedFDeriv ℝ j (Q a ∘ f a) (e a)) =O[L] fun _ ↦ (1 : ℝ) := by
  let z₁ : FormalMultilinearSeries ℝ G V := 0
  let z₂ : FormalMultilinearSeries ℝ E G := 0
  have h:= FormalMultilinearSeries.taylorComp_sub_taylorComp_isBigO (l := L) (n := j)
    (p₁ := fun a ↦ ftaylorSeries ℝ (Q a) (f a (e a))) (p₂ := fun _ ↦ z₁)
    (q₁ := fun a ↦ ftaylorSeries ℝ (f a) (e a)) (q₂ := fun _ ↦ z₂)
    (f := fun _ ↦ (1 : ℝ))
    (fun k hk ↦ (isBigO_one_iff ℝ).mp (hQb k (hk.trans hj)))
    (fun k hk ↦ (hQb k (hk.trans hj)).sub (isBigO_const_const (z₁ k) one_ne_zero L))
    (fun k hk ↦ (isBigO_one_iff ℝ).mp (hfb k (hk.trans hj)))
    (fun k _ ↦ (isBigO_one_iff ℝ).mp (isBigO_const_const (z₂ k) one_ne_zero L))
    (fun k hk ↦ (hfb k (hk.trans hj)).sub (isBigO_const_const (z₂ k) one_ne_zero L))
  have hjm : (j : ℕ∞ω) ≤ m := by exact_mod_cast hj
  refine (h.add (isBigO_const_const (z₁.taylorComp z₂ j) one_ne_zero L)).congr_left fun a ↦ ?_
  rw [iteratedFDeriv_comp (hQ a) (hf a) hjm]
  exact sub_add_cancel _ _

omit [NormedSpace ℝ E] in
/-- A continuous function is bounded along points of a compact set. -/
theorem isBigO_lowPre_of_isCompact {X : Type*} [TopologicalSpace X] {F : X → E} (hF : Continuous F)
    {K : Set X} (hK : IsCompact K) {c : A → X} (hc : ∀ a, c a ∈ K) :
    (fun a ↦ F (c a)) =O[L] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  exact IsBigO.of_bound C (.of_forall fun a ↦ by
    simpa only [norm_one, mul_one] using hC _ (hc a))

omit [NormedSpace ℝ E] in
/-- A continuous function takes close values at close points of a compact set. -/
theorem isLittleO_lowPre_of_isCompact {X : Type*} [PseudoMetricSpace X] {F : X → E}
    (hF : Continuous F) {K : Set X} (hK : IsCompact K) {c₁ c₂ : A → X} (h₁ : ∀ a, c₁ a ∈ K)
    (h₂ : ∀ a, c₂ a ∈ K) (hd : Tendsto (fun a ↦ dist (c₁ a) (c₂ a)) L (𝓝 0)) :
    (fun a ↦ F (c₁ a) - F (c₂ a)) =o[L] fun _ ↦ (1 : ℝ) := by
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  obtain ⟨η, hη, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  filter_upwards [hd.eventually_lt_const hη] with a ha
  rw [norm_one, mul_one, ← dist_eq_norm]
  exact (hclose _ (h₁ a) _ (h₂ a) ha).le

private theorem isLittleO_lowPre_sub {X Z : Type*} [TopologicalSpace X] [NormedAddCommGroup Z]
    {F : X → Z} (hF : Continuous F) (x : X) :
    (fun a ↦ F a - F x) =o[𝓝 x] fun _ ↦ (1 : ℝ) := by
  rw [isLittleO_one_iff, ← sub_self (F x)]
  exact (hF.tendsto x).sub_const _

/-- The jets of a family composed with a smooth map are jointly continuous. -/
theorem continuous_lowPre_family_jet_comp {Ω : Type*} [TopologicalSpace Ω] {q : Ω × G → V}
    {Φ : E → G} {m : ℕ} (hq : ∀ s, ContDiff ℝ m fun x ↦ q (s, x)) (hΦ : ContDiff ℝ m Φ)
    (hjet : ∀ k ≤ m, Continuous fun w : Ω × G ↦ iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    {j : ℕ} (hj : j ≤ m) :
    Continuous fun w : Ω × E ↦ iteratedFDeriv ℝ j (fun x ↦ q (w.1, Φ x)) w.2 := by
  have hcj (k : ℕ) (hk : k ≤ m) : Continuous fun x ↦ iteratedFDeriv ℝ k Φ x :=
    hΦ.continuous_iteratedFDeriv (by exact_mod_cast hk)
  refine continuous_iff_continuousAt.mpr fun w ↦ ?_
  have h := isLittleO_lowPre_jet_comp (L := 𝓝 w) (Q₁ := fun a x ↦ q (a.1, x))
    (Q₂ := fun _ x ↦ q (w.1, x)) (f₁ := fun _ ↦ Φ) (f₂ := fun _ ↦ Φ) (e₁ := fun a ↦ a.2)
    (e₂ := fun _ ↦ w.2) hj (fun a ↦ (hq a.1).contDiffAt) (fun _ ↦ (hq w.1).contDiffAt)
    (fun _ ↦ hΦ.contDiffAt) (fun _ ↦ hΦ.contDiffAt)
    (fun _ _ ↦ isBigO_const_const _ one_ne_zero _)
    (fun k hk ↦ isLittleO_lowPre_sub
      ((hjet k hk).comp (continuous_fst.prodMk (hΦ.continuous.comp continuous_snd))) w)
    (fun _ _ ↦ isBigO_const_const _ one_ne_zero _)
    (fun k hk ↦ isLittleO_lowPre_sub ((hcj k hk).comp continuous_snd) w)
  exact tendsto_sub_nhds_zero_iff.mp ((isLittleO_one_iff ℝ).mp h)

/-- A map smooth on an open set agrees with a globally smooth map near every point of a compact
subset. -/
theorem exists_lowPre_contDiff_eventuallyEq [FiniteDimensional ℝ E] {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {Ψ : E → G} (hΨ : ∀ x ∈ U, ContDiffAt ℝ ∞ Ψ x) :
    ∃ Ψ' : E → G, ContDiff ℝ ∞ Ψ' ∧ ∀ x ∈ K, Ψ' =ᶠ[𝓝 x] Ψ := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨Ψ', hΨ', -, he, -⟩ := exists_contDiff_eqOn_of_contDiffAt hU hK' hK'U hΨ
  exact ⟨Ψ', hΨ', fun x hx ↦
    Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hKK' hx)) he⟩

/-- A family of tests composed with a map smooth near a compact set: if the inner jets approach each
other, so do the jets of the compositions, uniformly in the parameter of the family. -/
theorem isLittleO_lowPre_family_comp {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ G] {q : Ω × H → V}
    {Ψ : G → H} {m j : ℕ} (hj : j ≤ m) (hq : ∀ s, ContDiff ℝ m fun x ↦ q (s, x))
    (hjet : ∀ k ≤ m, Continuous fun w : Ω × H ↦ iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    {U K : Set G} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΨ : ∀ x ∈ U, ContDiffAt ℝ ∞ Ψ x) {s : A → Ω} {f₁ f₂ : A → E → G} {e : A → E}
    (hf₁ : ∀ a, ContDiffAt ℝ m (f₁ a) (e a)) (hf₂ : ∀ a, ContDiffAt ℝ m (f₂ a) (e a))
    (h₁ : ∀ a, f₁ a (e a) ∈ K) (h₂ : ∀ a, f₂ a (e a) ∈ K)
    (hfb : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (f₂ a) (e a)) =O[L] fun _ ↦ (1 : ℝ))
    (hfd : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (f₁ a) (e a) -
      iteratedFDeriv ℝ k (f₂ a) (e a)) =o[L] fun _ ↦ (1 : ℝ)) :
    (fun a ↦ iteratedFDeriv ℝ j (fun x ↦ q (s a, Ψ (f₁ a x))) (e a) -
      iteratedFDeriv ℝ j (fun x ↦ q (s a, Ψ (f₂ a x))) (e a)) =o[L] fun _ ↦ (1 : ℝ) := by
  obtain ⟨Ψ', hΨ', he⟩ := exists_lowPre_contDiff_eventuallyEq hU hK hKU hΨ
  have hΨm : ContDiff ℝ m Ψ' := hΨ'.of_le (by exact_mod_cast le_top)
  have hQ (t : Ω) : ContDiff ℝ m fun x ↦ q (t, Ψ' x) := (hq t).comp hΨm
  have hQK : IsCompact ((univ : Set Ω) ×ˢ K) := isCompact_univ.prod hK
  have hcont (k : ℕ) (hk : k ≤ m) := continuous_lowPre_family_jet_comp hq hΨm hjet hk
  have hdist : Tendsto (fun a ↦ dist (s a, f₁ a (e a)) (s a, f₂ a (e a))) L (𝓝 0) := by
    have h₀ := (isLittleO_one_iff ℝ).mp (hfd 0 (Nat.zero_le _))
    have h : Tendsto (fun a ↦ ‖f₁ a (e a) - f₂ a (e a)‖) L (𝓝 0) := by
      refine h₀.norm.congr' (.of_forall fun a ↦ ?_) |>.trans (by rw [norm_zero])
      rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
      exact (map_sub (continuousMultilinearCurryFin0 ℝ E G).symm (f₁ a (e a)) (f₂ a (e a))) ▸
        LinearIsometryEquiv.norm_map _ _
    refine h.congr fun a ↦ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
  have h := isLittleO_lowPre_jet_comp (L := L) (Q₁ := fun a x ↦ q (s a, Ψ' x))
    (Q₂ := fun a x ↦ q (s a, Ψ' x)) (f₁ := f₁) (f₂ := f₂) (e₁ := e) (e₂ := e) hj
    (fun a ↦ (hQ (s a)).contDiffAt) (fun a ↦ (hQ (s a)).contDiffAt) hf₁ hf₂
    (fun k hk ↦ isBigO_lowPre_of_isCompact (hcont k hk) hQK
      (c := fun a ↦ (s a, f₂ a (e a))) fun a ↦ ⟨mem_univ _, h₂ a⟩)
    (fun k hk ↦ isLittleO_lowPre_of_isCompact (hcont k hk) hQK
      (c₁ := fun a ↦ (s a, f₁ a (e a))) (c₂ := fun a ↦ (s a, f₂ a (e a)))
      (fun a ↦ ⟨mem_univ _, h₁ a⟩) (fun a ↦ ⟨mem_univ _, h₂ a⟩) hdist) hfb hfd
  refine h.congr_left fun a ↦ ?_
  have hjet_eq {f : E → G} (hf : ContDiffAt ℝ m f (e a)) (hfK : f (e a) ∈ K) :
      iteratedFDeriv ℝ j ((fun x ↦ q (s a, Ψ' x)) ∘ f) (e a) =
        iteratedFDeriv ℝ j (fun x ↦ q (s a, Ψ (f x))) (e a) := by
    refine Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ j)
    filter_upwards [hf.continuousAt.eventually (he _ hfK)] with x hx
    exact congrArg (fun y ↦ q (s a, y)) hx
  rw [hjet_eq (hf₁ a) (h₁ a), hjet_eq (hf₂ a) (h₂ a)]

/-- The compositions with bounded inner jets have bounded jets, uniformly in the parameter. -/
theorem isBigO_lowPre_family_comp {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ G] {q : Ω × H → V}
    {Ψ : G → H} {m j : ℕ} (hj : j ≤ m) (hq : ∀ s, ContDiff ℝ m fun x ↦ q (s, x))
    (hjet : ∀ k ≤ m, Continuous fun w : Ω × H ↦ iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    {U K : Set G} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΨ : ∀ x ∈ U, ContDiffAt ℝ ∞ Ψ x) {s : A → Ω} {f : A → E → G} {e : A → E}
    (hf : ∀ a, ContDiffAt ℝ m (f a) (e a)) (h : ∀ a, f a (e a) ∈ K)
    (hfb : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (f a) (e a)) =O[L] fun _ ↦ (1 : ℝ)) :
    (fun a ↦ iteratedFDeriv ℝ j (fun x ↦ q (s a, Ψ (f a x))) (e a)) =O[L] fun _ ↦ (1 : ℝ) := by
  obtain ⟨Ψ', hΨ', he⟩ := exists_lowPre_contDiff_eventuallyEq hU hK hKU hΨ
  have hΨm : ContDiff ℝ m Ψ' := hΨ'.of_le (by exact_mod_cast le_top)
  have hcont (k : ℕ) (hk : k ≤ m) := continuous_lowPre_family_jet_comp hq hΨm hjet hk
  refine (isBigO_lowPre_jet_comp (L := L) (Q := fun a x ↦ q (s a, Ψ' x)) (f := f) (e := e) hj
    (fun a ↦ ((hq (s a)).comp hΨm).contDiffAt) hf
    (fun k hk ↦ isBigO_lowPre_of_isCompact (hcont k hk) (isCompact_univ.prod hK)
      (c := fun a ↦ (s a, f a (e a))) fun a ↦ ⟨mem_univ _, h a⟩) hfb).congr_left fun a ↦ ?_
  refine Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ j)
  filter_upwards [(hf a).continuousAt.eventually (he _ (h a))] with x hx
  exact congrArg (fun y ↦ q (s a, y)) hx

/-- Multiplication by a fixed smooth function preserves the convergence of real jets. -/
theorem isLittleO_lowPre_jet_smul {h₁ h₂ : A → E → ℝ} {χ : E → V} {e : A → E} {m j : ℕ} (hj : j ≤ m)
    (h₁s : ∀ a, ContDiff ℝ m (h₁ a)) (h₂s : ∀ a, ContDiff ℝ m (h₂ a)) (hχ : ContDiff ℝ m χ)
    (hχb : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k χ (e a)) =O[L] fun _ ↦ (1 : ℝ))
    (hd : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (h₁ a) (e a) - iteratedFDeriv ℝ k (h₂ a) (e a))
      =o[L] fun _ ↦ (1 : ℝ)) :
    (fun a ↦ iteratedFDeriv ℝ j (fun z ↦ h₁ a z • χ z) (e a) -
      iteratedFDeriv ℝ j (fun z ↦ h₂ a z • χ z) (e a)) =o[L] fun _ ↦ (1 : ℝ) := by
  have hjm : (j : ℕ∞ω) ≤ m := by exact_mod_cast hj
  have hsum : (fun a ↦ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (h₁ a) (e a) - iteratedFDeriv ℝ i (h₂ a) (e a)‖ *
        ‖iteratedFDeriv ℝ (j - i) χ (e a)‖) =o[L] fun _ ↦ (1 : ℝ) := by
    refine IsLittleO.fun_sum fun i hi ↦ ?_
    have hi' : i ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
    have h := ((hd i hi').norm_left.const_mul_left (j.choose i : ℝ)).mul_isBigO
      (hχb (j - i) ((Nat.sub_le _ _).trans hj)).norm_left
    simpa only [mul_one] using h
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [hsum.bound hε] with a ha
  rw [norm_one, mul_one] at ha ⊢
  have hs₁ : ContDiff ℝ m fun z ↦ h₁ a z • χ z := (h₁s a).smul hχ
  have hs₂ : ContDiff ℝ m fun z ↦ h₂ a z • χ z := (h₂s a).smul hχ
  rw [← iteratedFDeriv_sub_apply (hs₁.of_le hjm).contDiffAt (hs₂.of_le hjm).contDiffAt]
  have he : ((fun z ↦ h₁ a z • χ z) - fun z ↦ h₂ a z • χ z) =
      fun z ↦ (h₁ a - h₂ a) z • χ z := by
    funext z
    exact (sub_smul _ _ _).symm
  rw [he]
  refine (norm_iteratedFDeriv_smul_le ((h₁s a).sub (h₂s a)) hχ (e a) hjm).trans
    ((Finset.sum_le_sum fun i hi ↦ ?_).trans ((le_abs_self _).trans ha))
  have hi' : i ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
  have him : (i : ℕ∞ω) ≤ m := by exact_mod_cast hi'
  have hsub : iteratedFDeriv ℝ i (fun x ↦ h₁ a x - h₂ a x) (e a) =
      iteratedFDeriv ℝ i (h₁ a) (e a) - iteratedFDeriv ℝ i (h₂ a) (e a) :=
    iteratedFDeriv_sub_apply ((h₁s a).of_le him).contDiffAt ((h₂s a).of_le him).contDiffAt
  exact (congrArg (fun v ↦ (j.choose i : ℝ) * ‖v‖ * ‖iteratedFDeriv ℝ (j - i) χ (e a)‖) hsub).le

end NLW
