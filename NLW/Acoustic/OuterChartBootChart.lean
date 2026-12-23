module

public import NLW.Acoustic.OuterChartBootMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The differentiated outgoing system as a chart system

Section 4.4, (4.29): the vectors `W_ml`, `P_ml` of the derivatives `(ε² ∂ₛ)^m ∂^l` of a solution of
(4.19), with the corrected matrix `I + ε K_l`, form a solution in the sense of
`BootChart.IsSolution`. The right sides are defined by the left sides here, so what is proved is the
regularity and the matrix symmetry; the equation fields hold by definition. The differentiated PDE
is in `OuterChartBootSource` (`IsSystem.velocity_source`, `IsSystem.gradient_source`).
-/

public section

namespace NLW

open Set Multiset
open scoped Topology

namespace ChartSystem

/-- The chart system for `(ε² ∂ₛ)^m ∂^l`, with entries indexed by the words. -/
@[expose] noncomputable def chart (S : ChartSystem) (ε : ℝ) (η : BootLetter → Fin 2 → ℝ)
    (m l : ℕ) : BootChart BootPlane BootLetter (Fin l → BootLetter) where
  A := S.A ε 0
  As := fun t x ↦ (ε ^ 2)⁻¹ * S.A ε {none} t x
  d := fun t x ↦ 1 + ε * S.d 0 t x
  S := fun t x I J ↦ bootUnit I J +
    ε * chartMatrix (S.kc 0 t x) (fun i j ↦ S.kT j {some i} t x) I J
  Ss := fun t x I J ↦ ε * chartMatrix ((ε ^ 2)⁻¹ * S.kc {none} t x)
    (fun i j ↦ (ε ^ 2)⁻¹ * S.kT j (none ::ₘ {some i}) t x) I J
  R := fun t x I J ↦ S.c 0 t x * bootUnit I J + chartSlope (fun i j ↦ S.T₁ j {some i} t x) I J
  T := fun t x j ↦ S.T₀ j / ε + S.T₁ j 0 t x
  dT := fun t x j ↦ S.T₁ j {some j} t x
  dd := fun t x j ↦ ε * S.d {some j} t x
  DS := fun t x j I J ↦ ε * chartMatrix (S.kc {some j} t x)
    (fun i j' ↦ S.kT j' (some j ::ₘ {some i}) t x) I J
  W := fun t x I ↦ S.w (chartWord m (chartIndex I)) t x
  Wt := fun t x I ↦ (ε ^ 2)⁻¹ * S.w (none ::ₘ chartWord m (chartIndex I)) t x
  F := fun t x I ↦ S.A ε 0 t x * ((ε ^ 2)⁻¹ * S.w (none ::ₘ chartWord m (chartIndex I)) t x) +
    (∑ j, (S.T₀ j / ε + S.T₁ j 0 t x) * S.w (some j ::ₘ chartWord m (chartIndex I)) t x) +
    (1 + ε * S.d 0 t x) / (2 * ε) *
      (∑ j, ∑ v, η j v * S.p v (some j ::ₘ chartWord m (chartIndex I)) t x) +
    (m * ((ε ^ 2)⁻¹ * S.A ε {none} t x) * S.w (chartWord m (chartIndex I)) t x +
      ∑ J, (S.c 0 t x * bootUnit I J + chartSlope (fun i j ↦ S.T₁ j {some i} t x) I J) *
        S.w (chartWord m (chartIndex J)) t x)
  DW := fun t x j I ↦ S.w (some j ::ₘ chartWord m (chartIndex I)) t x
  P := fun t x v I ↦ S.p v (chartWord m (chartIndex I)) t x
  Pt := fun t x v I ↦ (ε ^ 2)⁻¹ * S.p v (none ::ₘ chartWord m (chartIndex I)) t x
  H := fun t x v I ↦ (ε ^ 2)⁻¹ * S.p v (none ::ₘ chartWord m (chartIndex I)) t x +
    (1 + ε * S.d 0 t x) / (2 * ε) *
      ∑ j, η j v * S.w (some j ::ₘ chartWord m (chartIndex I)) t x
  DP := fun t x j v I ↦ S.p v (some j ::ₘ chartWord m (chartIndex I)) t x

variable {S : ChartSystem} {ε c a b : ℝ} {K : ℕ} {η : BootLetter → Fin 2 → ℝ} {m l : ℕ}
  {V : ℝ → Set BootPlane}

theorem card_word (m : ℕ) (I : Fin l → BootLetter) : card (chartWord m (chartIndex I)) = m + l := by
  rw [← chartRadial_add_spatial, chartRadial_word, chartSpatial_word, card_chartIndex]

/-- Regularity and matrix symmetry of the chart system of the differentiated fields, for all `m + l`
below the order of the jets. Its sources are defined as the left sides of the equations, so the
equations hold by definition; for the differentiated PDE ((4.29)) see `IsSystem.velocity_source` and
`IsSystem.gradient_source` in `OuterChartBootSource`. -/
theorem IsSystem.isSolution (hS : S.IsSystem ε c a b K η V) (hε : ε ≠ 0) (hK : 2 ≤ K)
    (hml : m + l < K) : (S.chart ε η m l).IsSolution bootCurve η ε m a b V := by
  have hA := hS.jet_A hε
  have h0 : card (0 : Multiset ChartMixed) < K := by rw [card_zero]; omega
  have h1 (i : ChartMixed) : card ({i} : Multiset ChartMixed) < K := by
    rw [Multiset.card_singleton]; omega
  have h2 (i k : ChartMixed) : card (i ::ₘ {k} : Multiset ChartMixed) ≤ K := by
    rw [card_cons, Multiset.card_singleton]; omega
  have hw (I : Fin l → BootLetter) : card (chartWord m (chartIndex I)) < K := by
    rw [card_word]; exact hml
  have hw' (i : ChartMixed) (I : Fin l → BootLetter) : card (i ::ₘ chartWord m (chartIndex I)) ≤ K := by
    rw [card_cons]; exact hw I
  have cM (z₀ : Multiset ChartMixed) (z : BootLetter → Multiset ChartMixed) (h₀ : card z₀ ≤ K)
      (h : ∀ i, card (z i) ≤ K) (r r' : ℝ) (I J : Fin l → BootLetter) :
      ContinuousOn (fun q : ℝ × BootPlane ↦ chartMatrix (r * S.kc z₀ q.1 q.2)
        (fun i j ↦ r' * S.kT j (z i) q.1 q.2) I J) (Icc a b ×ˢ univ) :=
    continuousOn_chartMatrix (continuousOn_const.mul (hS.coef_kc.jet.cont _ h₀))
      (fun i j ↦ continuousOn_const.mul ((hS.coef_kT j).jet.cont _ (h i))) I J
  have cM₁ (z₀ : Multiset ChartMixed) (z : BootLetter → Multiset ChartMixed) (h₀ : card z₀ ≤ K)
      (h : ∀ i, card (z i) ≤ K) (I J : Fin l → BootLetter) :
      ContinuousOn (fun q : ℝ × BootPlane ↦ chartMatrix (S.kc z₀ q.1 q.2)
        (fun i j ↦ S.kT j (z i) q.1 q.2) I J) (Icc a b ×ˢ univ) :=
    continuousOn_chartMatrix (hS.coef_kc.jet.cont _ h₀)
      (fun i j ↦ (hS.coef_kT j).jet.cont _ (h i)) I J
  have cR (I J : Fin l → BootLetter) : ContinuousOn (fun q : ℝ × BootPlane ↦
      S.c 0 q.1 q.2 * bootUnit I J + chartSlope (fun i j ↦ S.T₁ j {some i} q.1 q.2) I J)
      (Icc a b ×ˢ univ) := by
    refine ((hS.coef_c.jet.cont _ h0.le).mul continuousOn_const).add ?_
    unfold chartSlope
    refine continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    split_ifs
    · exact (hS.coef_T₁ j).jet.cont _ (h1 _).le
    · exact continuousOn_const
  have cA := hA.cont 0 h0.le
  have cAs := continuousOn_const (c := (ε ^ 2)⁻¹).mul (hA.cont {none} (h1 none).le)
  have cd : ContinuousOn (fun q : ℝ × BootPlane ↦ 1 + ε * S.d 0 q.1 q.2) (Icc a b ×ˢ univ) :=
    continuousOn_const.add (continuousOn_const.mul (hS.coef_d.jet.cont 0 h0.le))
  have cW (I : Fin l → BootLetter) := hS.jet_w.cont _ (hw I).le
  have cWi (i : ChartMixed) (I : Fin l → BootLetter) := hS.jet_w.cont _ (hw' i I)
  have cP (v : Fin 2) (I : Fin l → BootLetter) := (hS.jet_p v).cont _ (hw I).le
  have cPi (v : Fin 2) (i : ChartMixed) (I : Fin l → BootLetter) := (hS.jet_p v).cont _ (hw' i I)
  have cT (j : BootLetter) : ContinuousOn (fun q : ℝ × BootPlane ↦
      S.T₀ j / ε + S.T₁ j 0 q.1 q.2) (Icc a b ×ˢ univ) :=
    continuousOn_const.add ((hS.coef_T₁ j).jet.cont 0 h0.le)
  constructor
  · exact cA
  · exact cAs
  · exact cd
  · exact continuousOn_pi.mpr fun I ↦ continuousOn_pi.mpr fun J ↦ continuousOn_const.add
      (continuousOn_const.mul (cM₁ 0 (fun i ↦ {some i}) h0.le (fun i ↦ (h1 _).le) I J))
  · exact continuousOn_pi.mpr fun I ↦ continuousOn_pi.mpr fun J ↦ continuousOn_const.mul
      (cM {none} (fun i ↦ none ::ₘ {some i}) (h1 _).le (fun i ↦ h2 _ _) _ _ I J)
  · exact continuousOn_pi.mpr cT
  · exact continuousOn_pi.mpr fun j ↦ (hS.coef_T₁ j).jet.cont _ (h1 _).le
  · exact continuousOn_pi.mpr fun j ↦ continuousOn_const.mul (hS.coef_d.jet.cont _ (h1 _).le)
  · exact continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun I ↦ continuousOn_pi.mpr fun J ↦
      continuousOn_const.mul (cM₁ {some j} (fun i ↦ some j ::ₘ {some i}) (h1 _).le
        (fun i ↦ h2 _ _) I J)
  · exact continuousOn_pi.mpr cW
  · exact continuousOn_pi.mpr fun I ↦ continuousOn_const.mul (cWi none I)
  · refine continuousOn_pi.mpr fun I ↦ ((((cA.mul (continuousOn_const.mul (cWi none I))).add
      (continuousOn_finsetSum _ fun j _ ↦ (cT j).mul (cWi (some j) I))).add
      ((cd.div_const _).mul (continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun v _ ↦
        continuousOn_const.mul (cPi v (some j) I)))).add
      (((continuousOn_const.mul cAs).mul (cW I)).add
        (continuousOn_finsetSum _ fun J _ ↦ (cR I J).mul (cW J))))
  · exact continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun I ↦ cWi (some j) I
  · exact continuousOn_pi.mpr fun v ↦ continuousOn_pi.mpr fun I ↦ cP v I
  · exact continuousOn_pi.mpr fun v ↦ continuousOn_pi.mpr fun I ↦
      continuousOn_const.mul (cPi v none I)
  · exact continuousOn_pi.mpr fun v ↦ continuousOn_pi.mpr fun I ↦
      (continuousOn_const.mul (cPi v none I)).add ((cd.div_const _).mul
        (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (cWi (some j) I)))
  · exact continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun v ↦ continuousOn_pi.mpr fun I ↦
      cPi v (some j) I
  · intro t x I J
    have h : (bootUnit I J : ℝ) = bootUnit J I := by
      unfold bootUnit
      exact if_congr eq_comm rfl rfl
    change bootUnit I J + ε * chartMatrix _ _ I J = bootUnit J I + ε * chartMatrix _ _ J I
    rw [h, chartMatrix_symm]
  · exact fun t ht x ↦ hA.time 0 h0 t ht x
  · exact fun t ht x ↦ hasDerivAt_pi.mpr fun I ↦ hasDerivAt_pi.mpr fun J ↦
      ((hasDerivAt_chartMatrix (hS.coef_kc.jet.time 0 h0 t ht x)
        (fun i j ↦ (hS.coef_kT j).jet.time {some i} (h1 _) t ht x) I J).const_mul ε).const_add _
  · exact fun t ht x ↦ hasDerivAt_pi.mpr fun I ↦ hS.jet_w.time _ (hw I) t ht x
  · exact fun t ht x ↦ hasDerivAt_pi.mpr fun v ↦ hasDerivAt_pi.mpr fun I ↦
      (hS.jet_p v).time _ (hw I) t ht x
  · exact fun t ht j s x ↦ ((hS.coef_T₁ j).jet.space 0 h0 t ht j s x).const_add _
  · exact fun t ht j s x ↦ ((hS.coef_d.jet.space 0 h0 t ht j s x).const_mul ε).const_add _
  · exact fun t ht j s x ↦ hasDerivAt_pi.mpr fun I ↦ hasDerivAt_pi.mpr fun J ↦
      ((hasDerivAt_chartMatrix (hS.coef_kc.jet.space 0 h0 t ht j s x)
        (fun i j' ↦ (hS.coef_kT j').jet.space {some i} (h1 _) t ht j s x) I J).const_mul
          ε).const_add _
  · exact fun t ht j s x ↦ hasDerivAt_pi.mpr fun I ↦ hS.jet_w.space _ (hw I) t ht j s x
  · exact fun t ht j s x ↦ hasDerivAt_pi.mpr fun v ↦ hasDerivAt_pi.mpr fun I ↦
      (hS.jet_p v).space _ (hw I) t ht j s x
  · exact fun t _ x _ I ↦ rfl
  · exact fun t _ x _ v I ↦ rfl

end ChartSystem

end NLW
