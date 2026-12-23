module

public import NLW.Acoustic.OuterChartDataSystem
public import NLW.Acoustic.BaseFamilyOuterBootReaction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The outgoing problem as a chart system

Section 4.4, (4.19), (4.29): smooth periodic functions solving the difference system on a region of
the real chart descend to a solution `BootChart.IsSolution` of the differentiated system, for every
number of scaled radial derivatives and every length of spatial words. The sources are the explicit
commutators; no source bound is assumed or claimed.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- The scaled derivatives of a smooth periodic function form a jet on the
chart: continuous on the whole chart and differentiated by the letters, in the
order-free indexing by multisets of letters. -/
theorem outerChart_multiset_jet {ε : ℝ} (hε : ε ≠ 0) {f : OuterChartPoint → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : OuterChartPeriodic f) (s : Multiset (Option BootLetter)) :
    let u := fun s : Multiset (Option BootLetter) ↦
      outerChartField (outerChartWord (outerChartLetter ε) s.toList f)
    (Continuous fun z : ℝ × BootPlane ↦ u s z.1 z.2) ∧
    (∀ t x, HasDerivAt (u s · x) ((ε ^ 2)⁻¹ * u (none ::ₘ s) t x) t) ∧
    ∀ t j r x, HasDerivAt (fun r ↦ u s t (x + bootCurve j r))
      (u (some j ::ₘ s) t (x + bootCurve j r)) r := by
  intro u
  have hs := contDiff_outerChartWord (δ := outerChartLetter ε) hf s.toList
  have hps := hp.word (outerChartLetter ε) s.toList
  have hcons (c : Option BootLetter) : outerChartWord (outerChartLetter ε) (c ::ₘ s).toList f =
      inwardTraceDirectional (outerChartLetter ε c)
        (outerChartWord (outerChartLetter ε) s.toList f) := by
    rw [← outerChartWord_cons]
    apply outerChartWord_perm hf
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList]
  refine ⟨continuous_outerChartField hps hs.continuous, fun t x ↦ ?_, fun t j r x ↦ ?_⟩
  · refine (hasDerivAt_outerChartField_time hs t x).congr_deriv ?_
    simp only [u, hcons, outerChartField]
    have h : outerChartLetter ε none = ε ^ 2 • ((1 : ℝ), (0 : InwardTraceParameters)) := by
      simp [outerChartLetter]
    have h' : inwardTraceDirectional (outerChartLetter ε none)
        (outerChartWord (outerChartLetter ε) s.toList f) (t, outerChartSection x) = ε ^ 2 *
          inwardTraceDirectional (1, 0) (outerChartWord (outerChartLetter ε) s.toList f)
            (t, outerChartSection x) := by
      rw [h]
      exact (fderiv ℝ _ _).map_smul _ _
    rw [h', inv_mul_cancel_left₀ (pow_ne_zero 2 hε)]
  · simp only [u, hcons]
    exact hasDerivAt_outerChartField_space hs hps (fun j ↦ hps.directional _) t j r x

namespace OuterChartSystem

/-- Periodicity in the two angles of every function in the system. -/
structure IsPeriodic (S : OuterChartSystem) : Prop where
  A : OuterChartPeriodic S.A
  T₁ : ∀ j, OuterChartPeriodic (S.T₁ j)
  d : OuterChartPeriodic S.d
  c₀ : OuterChartPeriodic S.c₀
  c₁ : OuterChartPeriodic S.c₁
  f : OuterChartPeriodic S.f
  w : OuterChartPeriodic S.w
  p : ∀ v, OuterChartPeriodic (S.p v)

variable {l : ℕ}

/-- The fields `(ε² ∂ₛ)^m ∂^l w₁`, `(ε² ∂ₛ)^m ∂^l p₁` with the coefficients and sources of (4.29) on
the chart. The matrix `K` is the correction `K_l`. -/
@[expose] noncomputable def chart (S : OuterChartSystem) (ε : ℝ) (η : BootLetter → Fin 2 → ℝ)
    (K : (Fin l → BootLetter) → (Fin l → BootLetter) → OuterChartPoint → ℝ) (m : ℕ) :
    BootChart BootPlane BootLetter (Fin l → BootLetter) where
  A := outerChartField S.A
  As := outerChartField (outerChartTime S.A)
  d := outerChartField S.d
  S := outerChartField fun z i k ↦ bootUnit i k + ε * K i k z
  Ss := outerChartField fun z i k ↦ ε * outerChartTime (K i k) z
  R := outerChartField fun z i k ↦ S.c₀ z * bootUnit i k + S.slope i k z
  T := outerChartField fun z j ↦ S.T₀ j / ε + S.T₁ j z
  dT := outerChartField fun z j ↦ outerChartSpace j (S.T₁ j) z
  dd := outerChartField fun z j ↦ outerChartSpace j S.d z
  DS := outerChartField fun z j i k ↦ ε * outerChartSpace j (K i k) z
  W := outerChartField fun z i ↦ outerChartWord (outerChartLetter ε) (outerChartIndex m i) S.w z
  Wt := outerChartField fun z i ↦
    outerChartTime (outerChartWord (outerChartLetter ε) (outerChartIndex m i) S.w) z
  F := outerChartField fun z i ↦ S.velocitySource ε η m i z
  DW := outerChartField fun z j i ↦
    outerChartSpace j (outerChartWord (outerChartLetter ε) (outerChartIndex m i) S.w) z
  P := outerChartField fun z v i ↦
    outerChartWord (outerChartLetter ε) (outerChartIndex m i) (S.p v) z
  Pt := outerChartField fun z v i ↦
    outerChartTime (outerChartWord (outerChartLetter ε) (outerChartIndex m i) (S.p v)) z
  H := outerChartField fun z v i ↦ S.gradientSource ε η m i v z
  DP := outerChartField fun z j v i ↦
    outerChartSpace j (outerChartWord (outerChartLetter ε) (outerChartIndex m i) (S.p v)) z

variable {S : OuterChartSystem} {ε : ℝ} {η : BootLetter → Fin 2 → ℝ}

private theorem contDiff_list_sum {κ : Type*} (L : List κ) {g : κ → OuterChartPoint → ℝ}
    (hg : ∀ k, ContDiff ℝ ∞ (g k)) : ContDiff ℝ ∞ fun z ↦ (L.map fun k ↦ g k z).sum := by
  induction L with
  | nil => simpa using contDiff_const
  | cons k L ih => simpa only [List.map_cons, List.sum_cons] using (hg k).add ih

/-- Smooth functions which are periodic in the angles. -/
private def Good (f : OuterChartPoint → ℝ) : Prop := ContDiff ℝ ∞ f ∧ OuterChartPeriodic f

private theorem Good.add {f g : OuterChartPoint → ℝ} (hf : Good f) (hg : Good g) :
    Good fun z ↦ f z + g z := ⟨hf.1.add hg.1, hf.2.map₂ hg.2 (· + ·)⟩

private theorem Good.mul {f g : OuterChartPoint → ℝ} (hf : Good f) (hg : Good g) :
    Good fun z ↦ f z * g z := ⟨hf.1.mul hg.1, hf.2.map₂ hg.2 (· * ·)⟩

private theorem Good.const (c : ℝ) : Good fun _ ↦ c := ⟨contDiff_const, outerChartPeriodic_const c⟩

private theorem Good.sum {κ : Type*} (s : Finset κ) {g : κ → OuterChartPoint → ℝ}
    (hg : ∀ k, Good (g k)) : Good fun z ↦ ∑ k ∈ s, g k z :=
  ⟨ContDiff.sum fun k _ ↦ (hg k).1, OuterChartPeriodic.sum s fun k ↦ (hg k).2⟩

private theorem Good.directional {f : OuterChartPoint → ℝ} (hf : Good f) (v : OuterChartPoint) :
    Good (inwardTraceDirectional v f) :=
  ⟨contDiff_inwardTraceDirectional hf.1 v, hf.2.directional v⟩

private theorem Good.word {α : Type*} {f : OuterChartPoint → ℝ} (hf : Good f)
    (δ : α → OuterChartPoint) (w : List α) : Good (outerChartWord δ w f) :=
  ⟨contDiff_outerChartWord hf.1 w, hf.2.word δ w⟩

private theorem Good.splits {α : Type*} {f g : OuterChartPoint → ℝ} (hf : Good f) (hg : Good g)
    (δ : α → OuterChartPoint) (L : List (List α × List α)) :
    Good fun z ↦ (L.map fun q ↦ outerChartWord δ q.1 f z * outerChartWord δ q.2 g z).sum :=
  ⟨contDiff_list_sum L fun q ↦ ((hf.word δ q.1).mul (hg.word δ q.2)).1,
    OuterChartPeriodic.list_sum L fun q ↦ ((hf.word δ q.1).mul (hg.word δ q.2)).2⟩

private theorem Good.cont {κ : Type*} {g : κ → OuterChartPoint → ℝ} (hg : ∀ k, Good (g k)) :
    Continuous fun z : ℝ × BootPlane ↦ outerChartField (fun z k ↦ g k z) z.1 z.2 :=
  continuous_pi fun k ↦ continuous_outerChartField (hg k).2 (hg k).1.continuous

private theorem Good.cont₂ {κ κ' : Type*} {g : κ → κ' → OuterChartPoint → ℝ}
    (hg : ∀ i k, Good (g i k)) :
    Continuous fun z : ℝ × BootPlane ↦ outerChartField (fun z i k ↦ g i k z) z.1 z.2 :=
  continuous_pi fun i ↦ Good.cont (hg i)

private theorem Good.cont₃ {κ κ' κ'' : Type*} {g : κ → κ' → κ'' → OuterChartPoint → ℝ}
    (hg : ∀ j i k, Good (g j i k)) :
    Continuous fun z : ℝ × BootPlane ↦ outerChartField (fun z j i k ↦ g j i k z) z.1 z.2 :=
  continuous_pi fun j ↦ Good.cont₂ (hg j)

private theorem Good.time {κ : Type*} [Fintype κ] {g : κ → OuterChartPoint → ℝ}
    (hg : ∀ k, Good (g k)) (t : ℝ) (x : BootPlane) :
    HasDerivAt (outerChartField (fun z k ↦ g k z) · x)
      (outerChartField (fun z k ↦ outerChartTime (g k) z) t x) t :=
  hasDerivAt_pi.mpr fun k ↦ hasDerivAt_outerChartField_time (hg k).1 t x

private theorem Good.space {κ : Type*} [Fintype κ] {g : κ → OuterChartPoint → ℝ}
    (hg : ∀ k, Good (g k)) (t : ℝ) (j : BootLetter) (s : ℝ) (x : BootPlane) :
    HasDerivAt (fun r ↦ outerChartField (fun z k ↦ g k z) t (x + bootCurve j r))
      (outerChartField (fun z k ↦ outerChartSpace j (g k) z) t (x + bootCurve j s)) s :=
  hasDerivAt_pi.mpr fun k ↦ hasDerivAt_outerChartField_space (hg k).1 (hg k).2
    (fun _ ↦ (hg k).2.directional _) t j s x

private theorem good_velocitySource (hS : S.Smooth) (hp : S.IsPeriodic) (m : ℕ)
    (I : Fin l → BootLetter) : Good (S.velocitySource ε η m I) := by
  have gA : Good S.A := ⟨hS.A, hp.A⟩
  have gT (j) : Good (S.T₁ j) := ⟨hS.T₁ j, hp.T₁ j⟩
  have gd : Good S.d := ⟨hS.d, hp.d⟩
  have g₀ : Good S.c₀ := ⟨hS.c₀, hp.c₀⟩
  have g₁ : Good S.c₁ := ⟨hS.c₁, hp.c₁⟩
  have gf : Good S.f := ⟨hS.f, hp.f⟩
  have gw : Good S.w := ⟨hS.w, hp.w⟩
  have gp (v) : Good (S.p v) := ⟨hS.p v, hp.p v⟩
  have gt : Good (outerChartTime S.w) := gw.directional _
  have gs (j) : Good (outerChartSpace j S.w) := gw.directional _
  have h₁ := (g₁.mul gw).word (outerChartLetter ε) (outerChartIndex m I)
  have h₂ := g₀.splits gw (outerChartLetter ε) (outerChartSplits (outerChartIndex m I))
  have h₃ := (Good.sum Finset.univ fun k ↦ (gA.directional (0, outerChartDirection (I k))).mul
    (gt.word (outerChartLetter ε) (outerChartIndexErase m I k))).add
    (gA.splits gt (outerChartLetter ε) (outerChartHighSplits (outerChartIndex m I)))
  have h₄ := Good.sum Finset.univ fun j ↦ ((Good.const (m : ℝ)).mul
    (((gT j).directional (outerChartLetter ε none)).mul
      ((gs j).word (outerChartLetter ε) (outerChartIndex (m - 1) I)))).add
    ((gT j).splits (gs j) (outerChartLetter ε) (outerChartHighSplits (outerChartIndex m I)))
  have h₅ := (Good.const (1 / (2 * ε))).mul (Good.sum Finset.univ fun j ↦
    Good.sum Finset.univ fun v ↦ (Good.const (η j v)).mul
      (gd.splits ((gp v).directional (0, outerChartDirection j)) (outerChartLetter ε)
        (outerChartSplits (outerChartIndex m I))))
  have h := (gf.word (outerChartLetter ε) (outerChartIndex m I)).add
    ((Good.const (-1)).mul ((((h₁.add h₂).add h₃).add h₄).add h₅))
  have e : S.velocitySource ε η m I = _ := funext fun z ↦ show
    outerChartWord (outerChartLetter ε) (outerChartIndex m I) S.f z -
      S.velocityRest ε η m I z = outerChartWord (outerChartLetter ε) (outerChartIndex m I) S.f z +
      (-1) * S.velocityRest ε η m I z by ring
  rw [e]
  exact h

private theorem good_gradientSource (hS : S.Smooth) (hp : S.IsPeriodic) (m : ℕ)
    (I : Fin l → BootLetter) (v : Fin 2) : Good (S.gradientSource ε η m I v) := by
  have gd : Good S.d := ⟨hS.d, hp.d⟩
  have gw : Good S.w := ⟨hS.w, hp.w⟩
  have h := (Good.const (-1)).mul ((Good.const (1 / (2 * ε))).mul (Good.sum Finset.univ fun j ↦
    (Good.const (η j v)).mul (gd.splits gw (outerChartLetter ε)
      (outerChartSplits (some j :: outerChartIndex m I)))))
  have e : S.gradientSource ε η m I v = _ := funext fun z ↦ neg_eq_neg_one_mul _
  rw [e]
  exact h

/-- Smooth periodic solutions of the difference system (4.19) on an open region give solutions of
the differentiated system (4.29) on every family of chart sets lying over that region. The symmetric
smooth periodic matrix `K` is arbitrary here. Nothing is assumed about the size of the fields. -/
theorem isSolution_chart (hS : S.Smooth) (hp : S.IsPeriodic) {Ω : Set OuterChartPoint}
    (hΩ : IsOpen Ω) (h : S.Solves ε η Ω)
    {K : (Fin l → BootLetter) → (Fin l → BootLetter) → OuterChartPoint → ℝ}
    (hK : ∀ i k, ContDiff ℝ ∞ (K i k)) (hKp : ∀ i k, OuterChartPeriodic (K i k))
    (hKs : ∀ i k, K i k = K k i) (m : ℕ) {a b : ℝ} {U : ℝ → Set BootPlane}
    (hU : ∀ t ∈ Ioo a b, ∀ x ∈ U t, (t, outerChartSection x) ∈ Ω) :
    (S.chart ε η K m).IsSolution bootCurve η ε m a b U := by
  have gA : Good S.A := ⟨hS.A, hp.A⟩
  have gT (j) : Good fun z ↦ S.T₀ j / ε + S.T₁ j z := (Good.const _).add ⟨hS.T₁ j, hp.T₁ j⟩
  have gT₁ (j) : Good (S.T₁ j) := ⟨hS.T₁ j, hp.T₁ j⟩
  have gd : Good S.d := ⟨hS.d, hp.d⟩
  have gK (i k) : Good (K i k) := ⟨hK i k, hKp i k⟩
  have gS (i k) : Good fun z ↦ bootUnit i k + ε * K i k z :=
    (Good.const _).add ((Good.const _).mul (gK i k))
  have gw : Good S.w := ⟨hS.w, hp.w⟩
  have gp (v) : Good (S.p v) := ⟨hS.p v, hp.p v⟩
  have gW (i : Fin l → BootLetter) :
      Good (outerChartWord (outerChartLetter ε) (outerChartIndex m i) S.w) := gw.word _ _
  have gP (v) (i : Fin l → BootLetter) :
      Good (outerChartWord (outerChartLetter ε) (outerChartIndex m i) (S.p v)) := (gp v).word _ _
  have dS (v : OuterChartPoint) (i k) :
      inwardTraceDirectional v (fun z ↦ bootUnit i k + ε * K i k z) =
        fun z ↦ ε * inwardTraceDirectional v (K i k) z := by
    rw [outerChartDirectional_add' contDiff_const (contDiff_const.mul (hK i k)),
      outerChartDirectional_const', outerChartDirectional_mul' contDiff_const (hK i k),
      outerChartDirectional_const']
    simp only [zero_mul, zero_add]
  have gKt (i k) : Good fun z ↦ ε * outerChartTime (K i k) z :=
    (Good.const ε).mul ((gK i k).directional (1, 0))
  have gKs (j i k) : Good fun z ↦ ε * outerChartSpace j (K i k) z :=
    (Good.const ε).mul ((gK i k).directional (0, outerChartDirection j))
  have gWt (i : Fin l → BootLetter) : Good (outerChartTime
      (outerChartWord (outerChartLetter ε) (outerChartIndex m i) S.w)) := (gW i).directional _
  have gWs (j) (i : Fin l → BootLetter) : Good (outerChartSpace j
      (outerChartWord (outerChartLetter ε) (outerChartIndex m i) S.w)) := (gW i).directional _
  have gPt (v) (i : Fin l → BootLetter) : Good (outerChartTime
      (outerChartWord (outerChartLetter ε) (outerChartIndex m i) (S.p v))) :=
    (gP v i).directional _
  have gPs (j v) (i : Fin l → BootLetter) : Good (outerChartSpace j
      (outerChartWord (outerChartLetter ε) (outerChartIndex m i) (S.p v))) :=
    (gP v i).directional _
  have gdT (j) : Good (outerChartSpace j (S.T₁ j)) := (gT₁ j).directional _
  have gdd (j) : Good (outerChartSpace j S.d) := gd.directional _
  have gF (i : Fin l → BootLetter) : Good (S.velocitySource ε η m i) :=
    good_velocitySource hS hp m i
  have gH (v) (i : Fin l → BootLetter) : Good (S.gradientSource ε η m i v) :=
    good_gradientSource hS hp m i v
  constructor
  · exact (continuous_outerChartField gA.2 gA.1.continuous).continuousOn
  · exact (continuous_outerChartField (gA.directional _).2 (gA.directional _).1.continuous).continuousOn
  · exact (continuous_outerChartField gd.2 gd.1.continuous).continuousOn
  · exact (Good.cont₂ gS).continuousOn
  · exact (Good.cont₂ gKt).continuousOn
  · exact (Good.cont gT).continuousOn
  · exact (Good.cont gdT).continuousOn
  · exact (Good.cont gdd).continuousOn
  · exact (Good.cont₃ gKs).continuousOn
  · exact (Good.cont gW).continuousOn
  · exact (Good.cont gWt).continuousOn
  · exact (Good.cont gF).continuousOn
  · exact (Good.cont₂ gWs).continuousOn
  · exact (Good.cont₂ gP).continuousOn
  · exact (Good.cont₂ gPt).continuousOn
  · exact (Good.cont₂ gH).continuousOn
  · exact (Good.cont₃ gPs).continuousOn
  · intro t x i k
    change bootUnit i k + ε * K i k _ = bootUnit k i + ε * K k i _
    rw [hKs i k, bootUnit, bootUnit, if_congr eq_comm rfl rfl]
  · exact fun t _ x ↦ hasDerivAt_outerChartField_time gA.1 t x
  · refine fun t _ x ↦ hasDerivAt_pi.mpr fun i ↦ (Good.time (gS i) t x).congr_deriv ?_
    funext k
    exact congrFun (dS (1, 0) i k) _
  · exact fun t _ x ↦ Good.time gW t x
  · exact fun t _ x ↦ hasDerivAt_pi.mpr fun v ↦ Good.time (gP v) t x
  · refine fun t _ j s x ↦ (hasDerivAt_outerChartField_space (gT j).1 (gT j).2
      (fun i ↦ (gT j).2.directional _) t j s x).congr_deriv ?_
    have e : inwardTraceDirectional ((0 : ℝ), outerChartDirection j)
        (fun z ↦ S.T₀ j / ε + S.T₁ j z) = outerChartSpace j (S.T₁ j) := by
      rw [outerChartDirectional_add' contDiff_const (hS.T₁ j), outerChartDirectional_const']
      simp only [zero_add]
      rfl
    rw [e]
    rfl
  · exact fun t _ j s x ↦ hasDerivAt_outerChartField_space gd.1 gd.2
      (fun i ↦ gd.2.directional _) t j s x
  · refine fun t _ j s x ↦ hasDerivAt_pi.mpr fun i ↦ (Good.space (gS i) t j s x).congr_deriv ?_
    funext k
    exact congrFun (dS (0, outerChartDirection j) i k) _
  · exact fun t _ j s x ↦ Good.space gW t j s x
  · exact fun t _ j s x ↦ hasDerivAt_pi.mpr fun v ↦ Good.space (gP v) t j s x
  · intro t ht x hx i
    have hv := h.word_velocity hS hΩ m i (hU t ht x hx)
    have e : ∑ k, (S.chart ε η K m).R t x i k * (S.chart ε η K m).W t x k =
        S.c₀ (t, outerChartSection x) * outerChartWord (outerChartLetter ε)
          (outerChartIndex m i) S.w (t, outerChartSection x) +
        ∑ J, S.slope i J (t, outerChartSection x) * outerChartWord (outerChartLetter ε)
          (outerChartIndex m J) S.w (t, outerChartSection x) := by
      change ∑ k, (S.c₀ (t, outerChartSection x) * bootUnit i k +
        S.slope i k (t, outerChartSection x)) * outerChartWord (outerChartLetter ε)
          (outerChartIndex m k) S.w (t, outerChartSection x) = _
      simp only [add_mul, Finset.sum_add_distrib, bootUnit, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [e]
    exact hv
  · exact fun t ht x hx v i ↦ h.word_gradient hS hΩ m i v (hU t ht x hx)

end OuterChartSystem

end NLW
