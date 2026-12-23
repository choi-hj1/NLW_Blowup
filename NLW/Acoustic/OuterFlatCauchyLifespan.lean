module

public import NLW.Acoustic.OuterFlatCauchyTrialEnergy
public import Mathlib.LinearAlgebra.Dimension.Finrank

import NLW.Acoustic.OuterFlatCauchyOde
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Galerkin solutions on a uniform time interval

Appendix B.2: in each finite dimensional space the tested system has a solution, in both directions,
on a time interval whose length depends only on the system, on the range of initial times and on the
`L²` bounds of the data through order nine.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A solution of the tested system for `|t - t₀| ≤ δ` with its regularity in
time. -/
structure IsTrialSolution (S : FlatSystem A) (V : Submodule ℝ (FlatPoint → ℝ)) (t₀ δ : ℝ)
    (u q : ℝ → A → FlatPoint → ℝ) : Prop where
  mem_u : ∀ t a, u t a ∈ V
  mem_q : ∀ t a, q t a ∈ V
  weak : ∀ t, |t - t₀| ≤ δ → S.IsWeak V t (u t) (q t)
  deriv : ∀ t, |t - t₀| ≤ δ → ∀ (w : List BootLetter) a x,
    HasDerivAt (fun s ↦ flatWord w (u s a) x) (flatWord w (q t a) x) t
  energy : ∀ n t, |t - t₀| ≤ δ → HasDerivAt (fun s ↦ S.flatEnergy n s (u s))
    (∑ w ∈ flatWords n, S.energyRate t (u t) (q t) w) t
  cont_u : ∀ (w : List BootLetter) a,
    ContinuousOn (fun p : ℝ × FlatPoint ↦ flatWord w (u p.1 a) p.2) ({t | |t - t₀| ≤ δ} ×ˢ univ)
  cont_q : ∀ (w : List BootLetter) a,
    ContinuousOn (fun p : ℝ × FlatPoint ↦ flatWord w (q p.1 a) p.2) ({t | |t - t₀| ≤ δ} ×ˢ univ)

namespace FlatSystem

variable {S : FlatSystem A} {c : ℝ}

/-- A solution of the ordinary differential equation for the coordinates is a
solution of the tested system. -/
private theorem isTrialSolution_of_ode (hS : S.IsRegular c) {d : ℕ} {e : Fin d → FlatPoint → ℝ}
    (he : ∀ k, IsFlat (e k)) (hli : LinearIndependent ℝ e) {V : Submodule ℝ (FlatPoint → ℝ)}
    (heV : ∀ k, e k ∈ V) (hspan : V ≤ Submodule.span ℝ (range e)) {t₀ δ : ℝ}
    {z : ℝ → A × Fin d → ℝ} (hz : ∀ t, |t - t₀| ≤ δ → HasDerivAt z (S.trialRate e (t, z t)) t) :
    IsTrialSolution S V t₀ δ (fun t ↦ trialField e (z t))
      fun t ↦ trialField e (S.trialRate e (t, z t)) := by
  have hzc : ContinuousOn z {t | |t - t₀| ≤ δ} := fun t ht ↦
    (hz t ht).continuousAt.continuousWithinAt
  have hword (w : List BootLetter) (a : A) {ζ : ℝ → A × Fin d → ℝ}
      (hζ : ContinuousOn ζ {t | |t - t₀| ≤ δ}) :
      ContinuousOn (fun p : ℝ × FlatPoint ↦ flatWord w (trialField e (ζ p.1) a) p.2)
        ({t | |t - t₀| ≤ δ} ×ˢ univ) := by
    simp only [flatWord_trialField he]
    exact (contDiff_trialField (fun k ↦ (he k).word w) a).continuous.comp_continuousOn
      (ContinuousOn.prodMk (hζ.comp (f := Prod.fst) (s := {t | |t - t₀| ≤ δ} ×ˢ univ)
        continuousOn_fst fun p hp ↦ hp.1) continuousOn_snd)
  refine ⟨fun t a ↦ trialField_mem heV _ a, fun t a ↦ trialField_mem heV _ a,
    fun t _ ↦ isWeak_trialRate hS he hli hspan (t, z t), fun t ht w a x ↦ ?_, fun n t ht ↦ ?_,
    fun w a ↦ hword w a hzc, fun w a ↦ ?_⟩
  · simp only [flatWord_trialField he]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact ((hasDerivAt_pi.mp (hz t ht)) (a, k)).mul_const _
  · have hG : Differentiable ℝ (trialEnergy S e n) :=
      (contDiff_trialEnergy hS he n).differentiable (by simp)
    have h₁ := (hG (t, z t)).hasFDerivAt
    have h₃ : HasDerivAt (fun s : ℝ ↦ (s, z s)) (1, S.trialRate e (t, z t)) t :=
      (hasDerivAt_id t).prodMk (hz t ht)
    have h₂ := h₁.comp_hasDerivAt t h₃
    rw [fderiv_trialEnergy hS he] at h₂
    exact h₂
  · exact hword w a ((contDiff_trialRate hS he hli).continuous.comp_continuousOn
      (continuousOn_id.prodMk hzc))

/-- Appendix B.2: the length of the time interval depends only on the system, on the range of
initial times and on the bound `K` of the data. -/
theorem IsRegular.exists_trial_solution (hS : S.IsRegular c) (α β K : ℝ) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ K' : ℝ, ∀ t₀ ∈ Icc α β, ∀ {V : Submodule ℝ (FlatPoint → ℝ)},
      IsFlatTrial V → Module.Finite ℝ V → ∀ u₀ : A → FlatPoint → ℝ, (∀ a, u₀ a ∈ V) →
      (∀ a, FlatL2 9 (u₀ a) K) → ∃ u q : ℝ → A → FlatPoint → ℝ, u t₀ = u₀ ∧
        IsTrialSolution S V t₀ δ u q ∧ ∀ t, |t - t₀| ≤ δ → ∀ a, FlatL2 9 (u t a) K' := by
  have hc := hS.pos
  -- The energy of the data.
  obtain ⟨L, hL, hmass⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup 0 (u a) (16 * K)) → FlatSup 0 (flatSubst (S.mass a) t u) C)
    (fun a _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
    fun a ↦ ((hS.mass a).exists_sup α β 0 (16 * K)).imp fun _ h ↦ h.2
  set E₀ : ℝ := (flatWords 9).card * ((Finset.univ : Finset A).card * (L * K ^ 2)) with hE₀
  set K' := √((E₀ + 1) / c)
  -- The rate of change of the energy.
  obtain ⟨C, hC, hrate⟩ := hS.exists_rate_le (α - 1) (β + 1) 5 le_rfl (max K' (16 * K')) (l := 7)
    (by norm_num) (by norm_num)
  set C' : ℝ := (flatWords 9).card * (C * max K' 1 ^ 2) with hC'def
  have hC' : 0 ≤ C' := by positivity
  refine ⟨min 1 (1 / (2 * (C' + 1))), by positivity, min_le_left _ _, K', ?_⟩
  set δ := min 1 (1 / (2 * (C' + 1)))
  have hδ : 0 < δ := by positivity
  have hδ₁ : C' * δ < 1 := by
    have h₁ : C' * δ ≤ C' * (1 / (2 * (C' + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC'
    refine h₁.trans_lt ?_
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith only [hC']
  intro t₀ ht₀ V hV hfin u₀ hu₀ hK
  -- A basis of the space.
  let b := Module.finBasis ℝ V
  let e : Fin (Module.finrank ℝ V) → FlatPoint → ℝ := fun k ↦ (b k : FlatPoint → ℝ)
  have heV (k : Fin (Module.finrank ℝ V)) : e k ∈ V := (b k).2
  have he (k : Fin (Module.finrank ℝ V)) : IsFlat (e k) := hV.flat _ (heV k)
  have hli : LinearIndependent ℝ e := b.linearIndependent.map' V.subtype V.ker_subtype
  have hspan : V ≤ Submodule.span ℝ (range e) := by
    intro φ hφ
    have h := b.sum_repr ⟨φ, hφ⟩
    have h' : ∑ k, b.repr ⟨φ, hφ⟩ k • e k = φ := by
      have h₁ := congrArg V.subtype h
      rw [map_sum] at h₁
      exact h₁
    rw [← h']
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let z₀ : A × Fin (Module.finrank ℝ V) → ℝ := fun i ↦ b.repr ⟨u₀ i.1, hu₀ i.1⟩ i.2
  have hz₀ : trialField e z₀ = u₀ := by
    funext a x
    have h := congrArg V.subtype (b.sum_repr ⟨u₀ a, hu₀ a⟩)
    rw [map_sum] at h
    have h' := congrFun h x
    rw [Finset.sum_apply] at h'
    exact h'
  have hu₀f (a : A) : IsFlat (u₀ a) := hV.flat _ (hu₀ a)
  have hstart : trialEnergy S e 9 (t₀, z₀) ≤ E₀ := by
    change S.flatEnergy 9 t₀ (trialField e z₀) ≤ E₀
    rw [hz₀]
    refine flatEnergy_le hS hu₀f (fun a x ↦ ?_) hK
    exact (le_abs_self _).trans (hmass a t₀ ht₀ u₀ hu₀f (fun a ↦
      ((hK a).lower (by norm_num)).sup (hu₀f a)) [] le_rfl x)
  have htime {t : ℝ} (ht : |t - t₀| ≤ δ) : t ∈ Icc (α - 1) (β + 1) := by
    have h₁ := abs_le.mp (ht.trans (min_le_left _ _))
    exact ⟨by linarith only [h₁.1, ht₀.1], by linarith only [h₁.2, ht₀.2]⟩
  have hbound {t : ℝ} {z : A × Fin (Module.finrank ℝ V) → ℝ}
      (hz : trialEnergy S e 9 (t, z) ≤ E₀ + 1) (a : A) : FlatL2 9 (trialField e z a) K' :=
    (flatL2_of_energy (t := t) hS (isFlat_trialField he z) a).mono
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hz hc.le))
  obtain ⟨ρ, hρ⟩ := exists_coordinate_bound hS he hli 9 (E₀ + 1)
  obtain ⟨z, hzt, hz⟩ := exists_ode_of_energy (contDiff_trialRate hS he hli)
    ((contDiff_trialEnergy hS he 9).differentiable (by simp)) hδ hC' z₀
    (by linarith only [hstart, hδ₁]) (fun t _ z hz ↦ hρ t z hz) fun t ht z hz ↦ by
      rw [fderiv_trialEnergy hS he]
      have hb := hbound hz
      have h₁ := (hrate t (htime ht) hV (fun a ↦ trialField_mem heV z a)
        (fun a ↦ trialField_mem heV _ a) (isWeak_trialRate hS he hli hspan (t, z))
        (fun a ↦ ((hb a).sup (k := 5) (isFlat_trialField he z a)).mono (le_max_right _ _))
        (fun a ↦ ((hb a).lower (by norm_num)).mono (le_max_left _ _)) (max K' 1) (le_max_right _ _)
        fun a ↦ (hb a).mono (le_max_left _ _)).2
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w hw ↦
        h₁ w (mem_flatWords.mp hw)).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨fun t ↦ trialField e (z t), fun t ↦ trialField e (S.trialRate e (t, z t)), ?_, ?_,
    fun t ht ↦ hbound (hz t ht).2⟩
  · change trialField e (z t₀) = u₀
    rw [hzt, hz₀]
  · exact isTrialSolution_of_ode hS he hli heV hspan fun t ht ↦ (hz t ht).1

end FlatSystem

end NLW
