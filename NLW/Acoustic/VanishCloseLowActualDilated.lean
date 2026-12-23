module

public import NLW.Acoustic.VanishCloseLowActualSymbol
public import NLW.Acoustic.VanishCloseLowActualGap
public import NLW.Acoustic.VanishCloseLowPreMetric

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symbols from coefficient fields with uniform jets

Lemma 8.7. The coefficients of the low rows are families of smooth fields in the position, one for
each time, which are constant outside a compact set and have fourteen uniform jets. A function of
the coefficients and of the frequency which is homogeneous in the frequency and in the unit of the
bracket gives a symbol with uniform jets.

* `VanishCloseLowActualField`: coefficient fields with uniform jets.
* `exists_lowActual_symbol_of_homogeneous`: symbols of homogeneous functions of the coefficients.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)

/-- A family of smooth fields in the position which are constant outside `K`, with fourteen jets
bounded by `D` at all times. -/
structure VanishCloseLowActualField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (K : Set Space) (y₀ : Space) (D : ℝ) (F : ℝ → Space → E) : Prop where
  smooth : ∀ t, ContDiff ℝ ∞ (F t)
  measurable : Measurable (uncurry F)
  exterior : ∀ t, ∀ y ∉ K, F t y = F t y₀
  jets : ∀ t, ∀ n ≤ 14, ∀ y, ‖iteratedFDeriv ℝ n (F t) y‖ ≤ D

section Dilated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_iteratedFDeriv_comp_clm_le {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] {f : G₂ → V}
    (hf : ContDiff ℝ ∞ f) (g : G₁ →L[ℝ] G₂) (hg : ‖g‖ ≤ 1) (n : ℕ) (x : G₁) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f (g x)) x‖ ≤ ‖iteratedFDeriv ℝ n f (g x)‖ := by
  have h := g.iteratedFDeriv_comp_right hf x (i := n) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hg)

/-- Functions of a coefficient field, of the scaled frequency and of the inverse bracket have
bounded jets, uniformly in the field and in the frequency. -/
private theorem exists_lowActual_dilated {I : Type*} {F : I → Space → E}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) {D : ℝ}
    (hFj : ∀ i, ∀ n ≤ 14, ∀ y, ‖iteratedFDeriv ℝ n (F i) y‖ ≤ D) {U Q : Set (E × Space × ℝ)}
    (hU : IsOpen U) (hQ : IsCompact Q) (hQU : Q ⊆ U) {Ψ : E × Space × ℝ → V}
    (hΨ : ∀ x ∈ U, ContDiffAt ℝ ∞ Ψ x)
    (hmem : ∀ i y ξ, (F i y, (J ξ)⁻¹ • ξ, (J ξ)⁻¹) ∈ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ n ≤ 14, ∀ y ξ, ‖iteratedFDeriv ℝ n
      (fun x : Space × Space ↦ Ψ (F i x.1, x.2, (J ξ)⁻¹)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C := by
  let A := I × Space × Space
  let e (a : A) : Space × Space := (a.2.1, (J a.2.2)⁻¹ • a.2.2)
  have hball (a : A) : (e a).2 ∈ closedBall (0 : Space) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (japaneseBracket_pos _).le, inv_mul_le_one₀ (japaneseBracket_pos _)]
    exact norm_le_japaneseBracket _
  have h₁ : LowPreJetClose (⊤ : Filter A) 14 e (fun a x ↦ F a.1 x.1) fun a x ↦ F a.1 x.1 := by
    refine .refl (fun a ↦ (((hF a.1).comp contDiff_fst).of_le (by simp)).contDiffAt) fun k hk ↦
      IsBigO.of_bound D (.of_forall fun a ↦ ?_)
    rw [norm_one, mul_one]
    exact (norm_iteratedFDeriv_comp_clm_le (hF a.1) (.fst ℝ Space Space)
      (ContinuousLinearMap.norm_fst_le ..) k (e a)).trans (hFj a.1 k hk _)
  have h₂ : LowPreJetClose (⊤ : Filter A) 14 e (fun _ x ↦ x.2) fun _ x ↦ x.2 := by
    refine .refl (fun a ↦ contDiff_snd.contDiffAt) fun k hk ↦ ?_
    have hid : ContDiff ℝ ∞ fun v : Space ↦ v := contDiff_id
    refine (isBigO_of_le _ fun a ↦ norm_iteratedFDeriv_comp_clm_le hid (.snd ℝ Space Space)
      (ContinuousLinearMap.norm_snd_le ..) k (e a)).trans ?_
    exact isBigO_lowPre_of_isCompact (hid.continuous_iteratedFDeriv (by exact_mod_cast le_top))
      (isCompact_closedBall (0 : Space) 1) (c := fun a ↦ (e a).2) hball
  have h₃ : LowPreJetClose (⊤ : Filter A) 14 e (fun a _ ↦ (J a.2.2)⁻¹) fun a _ ↦ (J a.2.2)⁻¹ :=
    lowPreJetClose_const_self isCompact_Icc (K := Icc (0 : ℝ) 1) fun a ↦
      ⟨inv_nonneg.2 (japaneseBracket_pos _).le, inv_le_one_of_one_le₀ (one_le_japaneseBracket _)⟩
  have h := h₁.prodMk (h₂.prodMk h₃)
  have hid : ContDiff ℝ ∞ fun x : Unit × V ↦ x.2 := contDiff_snd
  have hO (n : ℕ) (hn : n ≤ 14) := isBigO_lowPre_family_comp (L := (⊤ : Filter A)) (Ω := Unit)
    (q := fun x : Unit × V ↦ x.2) (m := 14) hn (fun _ ↦ contDiff_id)
    (fun k _ ↦ ((contDiff_id (𝕜 := ℝ) (E := V) (n := ∞)).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).comp continuous_snd) hU hQ hQU hΨ (s := fun _ ↦ ()) (e := e)
    (f := fun a x ↦ (F a.1 x.1, x.2, (J a.2.2)⁻¹)) h.left
    (fun a ↦ hmem a.1 a.2.1 a.2.2) h.bounded
  choose C hC using fun n : Fin 15 ↦ isBigO_top.1 (hO n (Nat.le_of_lt_succ n.2))
  refine ⟨∑ n, max (C n) 0, Finset.sum_nonneg fun n _ ↦ le_max_right _ _, fun i n hn y ξ ↦ ?_⟩
  have h₁ := hC ⟨n, Nat.lt_succ_of_le hn⟩ (i, y, ξ)
  rw [norm_one, mul_one] at h₁
  exact h₁.trans ((le_max_left _ _).trans (Finset.single_le_sum (f := fun n ↦ max (C n) 0)
    (fun n _ ↦ le_max_right _ _) (Finset.mem_univ _)))

/-- A function `s` of a coefficient field and of the frequency is a symbol of order `j`, with
uniform jets, if `s (r η) = r ^ j Ψ (F, η, 1 / r)` for a function `Ψ` which is smooth on a set
containing the relevant points in a compact part. -/
theorem exists_lowActual_symbol_of_homogeneous [MeasurableSpace E] (K : Set Space) (y₀ : Space)
    {D j : ℝ} {S : Set E} {U Q : Set (E × Space × ℝ)} (hU : IsOpen U) (hQ : IsCompact Q)
    (hQU : Q ⊆ U) {Ψ : E × Space × ℝ → ℂ} (hΨ : ∀ x ∈ U, ContDiffAt ℝ ∞ Ψ x) (hΨm : Measurable Ψ)
    (hmem : ∀ M ∈ S, ‖M‖ ≤ D → ∀ ξ : Space, (M, (J ξ)⁻¹ • ξ, (J ξ)⁻¹) ∈ Q)
    (hone : ∀ M ∈ S, ∀ ξ : Space, (M, ξ, 1) ∈ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → E} {s : Sym}, VanishCloseLowActualField K y₀ D F →
      (∀ t y, F t y ∈ S) →
      (∀ t y η r, 0 < r → s t y (r • η) = ((r ^ j : ℝ) : ℂ) * Ψ (F t y, η, r⁻¹)) →
      VanishCloseLowActualSymbol K y₀ j C s := by
  let I := {F : ℝ → Space → E // VanishCloseLowActualField K y₀ D F ∧ ∀ t y, F t y ∈ S} × ℝ
  obtain ⟨C, hC, hb⟩ := exists_lowActual_dilated (I := I) (F := fun i ↦ i.1.1 i.2)
    (fun i ↦ i.1.2.1.smooth i.2) (fun i ↦ i.1.2.1.jets i.2) hU hQ hQU hΨ
    (fun i y ξ ↦ hmem _ (i.1.2.2 i.2 y) (by
      simpa only [norm_iteratedFDeriv_zero] using i.1.2.1.jets i.2 0 (Nat.zero_le _) y) ξ)
  refine ⟨C, hC, fun {F s} hF hFS hs ↦ ?_⟩
  have he (t : ℝ) (y ξ : Space) : s t y ξ = Ψ (F t y, ξ, 1) := by
    have h := hs t y ξ 1 one_pos
    rwa [one_smul, Real.one_rpow, Complex.ofReal_one, one_mul, inv_one] at h
  refine ⟨fun t ↦ contDiff_iff_contDiffAt.2 fun x ↦ ?_, ?_, fun t y hy ↦ ?_, fun t n hn y ξ ↦ ?_⟩
  · have h : uncurry (s t) = fun x : Space × Space ↦ Ψ (F t x.1, x.2, 1) :=
      funext fun x ↦ he t x.1 x.2
    rw [h]
    exact (hΨ _ (hone _ (hFS t x.1) x.2)).comp x (((hF.smooth t).comp contDiff_fst).prodMk
      (contDiff_snd.prodMk contDiff_const)).contDiffAt
  · simp_rw [he]
    exact hΨm.comp ((hF.measurable.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (measurable_snd.snd.prodMk measurable_const))
  · funext ξ
    rw [he, he, hF.exterior t y hy]
  · have hJ := japaneseBracket_pos ξ
    have hf : (fun x : Space × Space ↦ s t x.1 (J ξ • x.2)) = fun x ↦
        ((J ξ ^ j : ℝ) : ℂ) • Ψ (F t x.1, x.2, (J ξ)⁻¹) := funext fun x ↦ hs t x.1 x.2 _ hJ
    have hQ' := hΨ _ (hQU (hmem _ (hFS t y) (by
      simpa only [norm_iteratedFDeriv_zero] using hF.jets t 0 (Nat.zero_le _) y) ξ))
    have hd : ContDiffAt ℝ n (fun x : Space × Space ↦ Ψ (F t x.1, x.2, (J ξ)⁻¹))
        (y, (J ξ)⁻¹ • ξ) := by
      refine ContDiffAt.of_le (n := ∞) ?_ (by exact_mod_cast le_top)
      exact ContDiffAt.comp (y, (J ξ)⁻¹ • ξ) (g := Ψ)
        (f := fun x : Space × Space ↦ (F t x.1, x.2, (J ξ)⁻¹)) hQ'
        (((hF.smooth t).comp contDiff_fst).prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt
    rw [hf, iteratedFDeriv_const_smul_apply' hd, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hJ.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb (⟨F, hF, hFS⟩, t) n hn y ξ) (Real.rpow_nonneg hJ.le _)

end Dilated

end NLW
