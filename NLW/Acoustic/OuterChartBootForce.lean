module

public import NLW.Acoustic.OuterChartBootRepresent
public import NLW.Acoustic.OuterChartBootSlab

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sources in the energy estimate

Section 4.4, after (4.29): the terms of top order in the sources, with one spatial derivative on
`d_B`, cost `O(|P|)` in the first equation and `O(|W|)` in the second. The remaining terms are the
sources in (4.31).
-/

public section

namespace NLW

open Set Multiset
open scoped Topology

section Length

variable {ι : Type*} [Fintype ι]

theorem bootLen_add_le_sum (u v : ι → ℝ) :
    bootLen (fun i ↦ u i + v i) ≤ bootLen u + ∑ i, |v i| := by
  have h₁ : bootLen (fun i ↦ u i + v i) ≤ bootLen u + bootLen v := by
    have h := norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)
    have e (w : ι → ℝ) : ‖WithLp.toLp 2 w‖ = bootLen w := by
      rw [EuclideanSpace.norm_eq]
      unfold bootLen
      simp only [Real.norm_eq_abs, sq_abs]
    rw [← WithLp.toLp_add, e, e, e] at h
    exact h
  exact h₁.trans (add_le_add le_rfl (bootLen_le_sum v))

theorem bootLen₂_add_le_sum (u v : Fin 2 → ι → ℝ) :
    bootLen₂ (fun a i ↦ u a i + v a i) ≤ bootLen₂ u + ∑ a, ∑ i, |v a i| := by
  have e (w : Fin 2 → ι → ℝ) : bootLen₂ w = bootLen fun z : Fin 2 × ι ↦ w z.1 z.2 := by
    unfold bootLen₂ bootLen
    rw [Fintype.sum_prod_type]
  rw [e, e u, ← Fintype.sum_prod_type (f := fun z : Fin 2 × ι ↦ |v z.1 z.2|)]
  exact bootLen_add_le_sum (fun z : Fin 2 × ι ↦ u z.1 z.2) fun z ↦ v z.1 z.2

end Length

/-- Partial sums of differentiated products are continuous on the time interval. -/
theorem ChartJet.continuousOn_part {a b : ℝ} {u v : ChartJet}
    (P : Multiset ChartMixed → Prop) [DecidablePred P] {s : Multiset ChartMixed}
    (hu : ∀ z, card z ≤ card s → ContinuousOn (fun q : ℝ × BootPlane ↦ u z q.1 q.2)
      (Icc a b ×ˢ univ))
    (hv : ∀ z, card z ≤ card s → ContinuousOn (fun q : ℝ × BootPlane ↦ v z q.1 q.2)
      (Icc a b ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × BootPlane ↦ ChartJet.part P u v s q.1 q.2) (Icc a b ×ˢ univ) := by
  unfold ChartJet.part
  refine continuousOn_multiset_sum _ fun p hp ↦ ?_
  obtain ⟨h₁, h₂, _⟩ := card_le_of_mem_antidiagonal (mem_filter.mp hp).1
  exact (hu _ h₁).mul (hv _ h₂)

namespace ChartSystem

/-- The sources of (4.29) for all words with `m` radial and `l` spatial derivatives, without the
terms of top order. -/
@[expose] noncomputable def forceVelocity (S : ChartSystem) (ε : ℝ) (η : BootLetter → Fin 2 → ℝ)
    (m l : ℕ) : ℝ → BootPlane → (Fin l → BootLetter) → ℝ :=
  fun t x I ↦ S.velocityRest ε η (chartWord m (chartIndex I)) t x

/-- The sources of the second equation. -/
@[expose] noncomputable def forceGradient (S : ChartSystem) (η : BootLetter → Fin 2 → ℝ)
    (m l : ℕ) : ℝ → BootPlane → Fin 2 → (Fin l → BootLetter) → ℝ :=
  fun t x v I ↦ S.gradientRest η v (chartWord m (chartIndex I)) t x

/-- The constant for the terms of top order. -/
@[expose] noncomputable def crossConstant (c : ℝ) (l : ℕ) : ℝ :=
  8 * 4 ^ l * (l + 1) * c ^ 2

variable {S : ChartSystem} {ε c a b : ℝ} {K m l : ℕ} {η : BootLetter → Fin 2 → ℝ} {H : ℝ → ℝ}
  {height : BootPlane → ℝ} {V : ℝ → Set BootPlane}

private theorem sum_words_le {f : (Fin l → BootLetter) → ℝ} {X : ℝ} (h : ∀ I, |f I| ≤ X) :
    ∑ I, |f I| ≤ 4 ^ l * X := by
  refine (Finset.sum_le_sum fun I _ ↦ h I).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun]
  simp

/-- One spatial derivative on `d_B` leaves an entry of the vector of the other
unknown at the same order. -/
private theorem spatial_part_le {u v : ChartJet} (σ : Multiset BootLetter) (hσ : card σ = l + 1)
    {t : ℝ} {x : BootPlane} {X : ℝ} (hc : 0 ≤ c) (hu : ∀ i : BootLetter, |u {some i} t x| ≤ c)
    (hv : ∀ I : Fin l → BootLetter, |v (chartWord m (chartIndex I)) t x| ≤ X) :
    |ChartJet.part ChartJet.IsSpatialLetter u v (chartWord m σ) t x| ≤ (l + 1) * (c * X) := by
  rw [ChartJet.part_spatial]
  refine Multiset.abs_sum_le_sum_abs.trans ?_
  rw [Multiset.map_map]
  have h : (σ.map ((fun x ↦ |x|) ∘ fun i ↦ u {some i} t x * v (chartWord m (σ.erase i)) t x)).sum ≤
      (σ.map fun _ ↦ c * X).sum := by
    refine sum_map_le_sum_map _ _ fun i hi ↦ ?_
    obtain ⟨I, hI⟩ := exists_chartIndex_eq (l := l) (σ.erase i)
      (by rw [card_erase_of_mem hi, hσ]; rfl)
    rw [Function.comp_apply, abs_mul, ← hI]
    exact mul_le_mul (hu i) (hv I) (abs_nonneg _) hc
  refine h.trans_eq ?_
  rw [map_const', sum_replicate, nsmul_eq_mul, hσ]
  push_cast
  ring

private theorem spatial_shift_le {u v : ChartJet} (I : Fin l → BootLetter) (j : BootLetter)
    {t : ℝ} {x : BootPlane} {X : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X)
    (hu : ∀ i : BootLetter, |u {some i} t x| ≤ c)
    (hv : ∀ I : Fin l → BootLetter, |v (chartWord m (chartIndex I)) t x| ≤ X) :
    |ChartJet.part ChartJet.IsSpatialLetter u (v.shift (some j)) (chartWord m (chartIndex I)) t x| ≤
      (l + 1) * (c * X) := by
  have hcX : 0 ≤ c * X := mul_nonneg hc hX
  rw [ChartJet.part_spatial]
  refine Multiset.abs_sum_le_sum_abs.trans ?_
  rw [Multiset.map_map]
  have h : ((chartIndex I).map ((fun x ↦ |x|) ∘ fun i ↦ u {some i} t x *
      v.shift (some j) (chartWord m ((chartIndex I).erase i)) t x)).sum ≤
      ((chartIndex I).map fun _ ↦ c * X).sum := by
    refine sum_map_le_sum_map _ _ fun i hi ↦ ?_
    have hpos : 0 < card (chartIndex I) := card_pos_iff_exists_mem.mpr ⟨i, hi⟩
    rw [card_chartIndex] at hpos
    obtain ⟨J, hJ⟩ := exists_chartIndex_eq (l := l) (j ::ₘ (chartIndex I).erase i)
      (by rw [card_cons, card_erase_of_mem hi, card_chartIndex]; exact Nat.succ_pred_eq_of_pos hpos)
    rw [Function.comp_apply, abs_mul, ChartJet.shift, cons_some_chartWord, ← hJ]
    exact mul_le_mul (hu i) (hv J) (abs_nonneg _) hc
  refine h.trans ?_
  rw [map_const', sum_replicate, nsmul_eq_mul, card_chartIndex]
  linarith only [hcX]

/-- The sources are continuous on the closed time interval. -/
theorem IsSystem.continuousOn_force (hS : S.IsSystem ε c a b (K + 1) η V) (hε : ε ≠ 0)
    (hml : m + l ≤ K) :
    ContinuousOn (fun q : ℝ × BootPlane ↦ S.forceVelocity ε η m l q.1 q.2) (Icc a b ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × BootPlane ↦ S.forceGradient η m l q.1 q.2) (Icc a b ×ˢ univ) := by
  have hs (I : Fin l → BootLetter) : card (chartWord m (chartIndex I)) ≤ K := by
    rw [card_word]; exact hml
  constructor
  · refine continuousOn_pi.mpr fun I ↦ ?_
    have hI := hs I
    have hA := hS.jet_A hε
    have cw (i : ChartMixed) (z : Multiset ChartMixed)
        (hz : card z ≤ card (chartWord m (chartIndex I))) :=
      hS.jet_w.cont (i ::ₘ z) (by rw [card_cons]; omega)
    refine ((continuousOn_const.mul (hS.coef_f.jet.cont _ (by omega)))).add
      ((continuousOn_const.mul (ChartJet.continuousOn_part _
        (fun z hz ↦ hA.cont z (by omega)) (cw none))).add
      ((continuousOn_const.mul ((hS.coef_g.jet.mul (hS.jet_q.mul hS.jet_w)).cont _ (by omega))).add
      ((continuousOn_const.mul (ChartJet.continuousOn_part _
        (fun z hz ↦ hS.coef_c.jet.cont z (by omega)) fun z hz ↦ hS.jet_w.cont z (by omega))).add
      ((continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
        (ChartJet.continuousOn_part _
          (fun z hz ↦ (hS.coef_T₁ j).jet.cont z (by omega)) (cw (some j)))).add
      (continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun v _ ↦ continuousOn_const.mul
        (ChartJet.continuousOn_part _
          (fun z hz ↦ hS.coef_d.jet.cont z (by omega))
          fun z hz ↦ (hS.jet_p v).cont (some j ::ₘ z) (by rw [card_cons]; omega)))))))
  · refine continuousOn_pi.mpr fun v ↦ continuousOn_pi.mpr fun I ↦ ?_
    have hI := hs I
    change ContinuousOn (fun q : ℝ × BootPlane ↦ ∑ j, -(η j v / 2) *
      ChartJet.part IsChartRest S.d S.w (some j ::ₘ chartWord m (chartIndex I)) q.1 q.2) _
    exact continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
      (ChartJet.continuousOn_part (s := some j ::ₘ chartWord m (chartIndex I)) IsChartRest
        (fun z hz ↦ hS.coef_d.jet.cont z (by rw [card_cons] at hz; omega))
        fun z hz ↦ hS.jet_w.cont z (by rw [card_cons] at hz; omega))

/-- Section 4.4, after (4.29): the right sides are the sources up to the terms of top order, which
are bounded by the other unknown at the same order. -/
theorem IsSystem.isSource
    (hS : S.IsSystem ε c a b (K + 1) η fun t ↦ {x | H t < height x}) (hε : ε ≠ 0) (hc : 0 ≤ c)
    (hη : ∀ i v, |η i v| ≤ c) (hH : ContinuousOn H (Icc a b)) (hh : Continuous height)
    (hml : m + l ≤ K) :
    (S.chart ε η m l).IsSource (crossConstant c l) a b (fun t ↦ {x | H t < height x})
      (S.forceVelocity ε η m l) (S.forceGradient η m l) := by
  have hs (I : Fin l → BootLetter) : card (chartWord m (chartIndex I)) ≤ K := by
    rw [card_word]; exact hml
  have hhalf (j : BootLetter) (v : Fin 2) : |-(η j v / 2)| ≤ c := by
    rw [abs_neg, abs_div, abs_two]
    have := hη j v
    linarith only [this, hc]
  have hd {t : ℝ} (ht : t ∈ Ioo a b) {x : BootPlane} (hx : H t < height x) (i : BootLetter) :
      |S.d {some i} t x| ≤ c := by
    have h := hS.coef_d.bound {some i} (by rw [Multiset.card_singleton]; omega) t
      ⟨ht.1.le, ht.2.le⟩ x hx
    have hr : chartRadial ({some i} : Multiset ChartMixed) = 0 := chartRadial_some i 0
    rwa [hr, pow_zero, mul_one] at h
  constructor
  · exact (hS.continuousOn_force hε hml).1
  · exact (hS.continuousOn_force hε hml).2
  · intro t ht x hx
    have e : (S.chart ε η m l).F t x = fun I ↦ S.forceVelocity ε η m l t x I +
        S.velocityCross η (chartWord m (chartIndex I)) t x := by
      funext I
      exact hS.velocity_source hε hH hh hml I ht hx
    rw [e]
    refine (bootLen_add_le_sum _ _).trans (add_le_add le_rfl ?_)
    set X := bootLen₂ ((S.chart ε η m l).P t x)
    have hX : 0 ≤ X := bootLen₂_nonneg _
    have hP (v : Fin 2) (I : Fin l → BootLetter) :
        |S.p v (chartWord m (chartIndex I)) t x| ≤ X :=
      abs_apply_le_bootLen₂ ((S.chart ε η m l).P t x) v I
    refine (sum_words_le (X := 8 * (c * ((l + 1) * (c * X)))) fun I ↦ ?_).trans_eq (by
      unfold crossConstant; ring)
    unfold velocityCross
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        (g := fun _ ↦ c * ((l + 1) * (c * X))) fun v _ ↦ ?_)).trans_eq ?_)
    · rw [abs_mul]
      exact mul_le_mul (hhalf j v) (spatial_shift_le I j hc hX (hd ht hx) (hP v)) (abs_nonneg _) hc
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
  · intro t ht x hx
    have e : (S.chart ε η m l).H t x = fun v I ↦ S.forceGradient η m l t x v I +
        S.gradientCross η v (chartWord m (chartIndex I)) t x := by
      funext v I
      exact hS.gradient_source hε hH hh hml I v ht hx
    rw [e]
    refine (bootLen₂_add_le_sum _ _).trans (add_le_add le_rfl ?_)
    set X := bootLen ((S.chart ε η m l).W t x)
    have hX : 0 ≤ X := bootLen_nonneg _
    have hW (I : Fin l → BootLetter) : |S.w (chartWord m (chartIndex I)) t x| ≤ X :=
      abs_apply_le_bootLen ((S.chart ε η m l).W t x) I
    refine (Finset.sum_le_sum fun v _ ↦ sum_words_le (X := 4 * (c * ((l + 1) * (c * X))))
      fun I ↦ ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold crossConstant
        push_cast
        ring)
    unfold gradientCross
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ c * ((l + 1) * (c * X))) fun j _ ↦ ?_).trans_eq ?_)
    · rw [abs_mul, cons_some_chartWord]
      exact mul_le_mul (hhalf j v) (spatial_part_le _ (by rw [card_cons, card_chartIndex]) hc
        (hd ht hx) hW) (abs_nonneg _) hc
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

end ChartSystem

end NLW
