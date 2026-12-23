module

public import NLW.Acoustic.VanishCloseLowActualRoot

import all NLW.Acoustic.VanishCloseLowActualDilated
import all NLW.Acoustic.VanishCloseLowActualRoot
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests of the position, the direction and the scaled frequency

(8.8): a test is evaluated at the variables of the member, with a cutoff near `ξ = 0`, and gives a
symbol of order zero. A smooth function of a slow parameter, of the position, of `ξ / ⟨ξ⟩` and of
the scaled frequency `H λ`, with compact support in the position and in the scaled frequency, is a
symbol of order zero, uniformly in the parameter, the metric and the scale.

* `exists_lowActual_slot_symbol`: the symbols of the tests.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)

private def slotRegion : Set (ℝ × Space × ℝ) := {x | 0 < x.2.2 ^ 2 + ‖x.2.1‖ ^ 2}

private def slotDirection (x : ℝ × Space × ℝ) : Space := (√(x.2.2 ^ 2 + ‖x.2.1‖ ^ 2))⁻¹ • x.2.1

private theorem contDiff_slotForm : ContDiff ℝ ∞ fun x : ℝ × Space × ℝ ↦ x.2.2 ^ 2 + ‖x.2.1‖ ^ 2 :=
  ((contDiff_snd.comp contDiff_snd).pow 2).add ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)

private theorem slotDirection_eq (ξ : Space) (x : Space) :
    (J (J ξ • x))⁻¹ • (J ξ • x) = slotDirection (0, x, (J ξ)⁻¹) := by
  have hJ := japaneseBracket_pos ξ
  have h : J (J ξ • x) = J ξ * √((J ξ)⁻¹ ^ 2 + ‖x‖ ^ 2) := by
    rw [← Real.sqrt_sq hJ.le, ← Real.sqrt_mul (sq_nonneg _), japaneseBracket, Real.sqrt_sq hJ.le]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg hJ.le]
    field_simp
  rw [h, slotDirection, smul_smul]
  congr 1
  field_simp

/-- The map `ξ / ⟨ξ⟩` has bounded jets in the dilated variables. -/
private theorem exists_slot_direction_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ 14, ∀ (y ξ : Space),
    ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ (J (J ξ • x.2))⁻¹ • (J ξ • x.2))
      (y, (J ξ)⁻¹ • ξ)‖ ≤ C := by
  let Q : Set (ℝ × Space × ℝ) := ({0} ×ˢ closedBall (0 : Space) 1 ×ˢ Icc (0 : ℝ) 1) ∩
    {x | 1 ≤ x.2.2 ^ 2 + ‖x.2.1‖ ^ 2}
  have hQ : IsCompact Q := (isCompact_singleton.prod ((isCompact_closedBall _ _).prod
    isCompact_Icc)).inter_right (isClosed_le continuous_const contDiff_slotForm.continuous)
  have hΨ (x : ℝ × Space × ℝ) (hx : x ∈ slotRegion) : ContDiffAt ℝ ∞ slotDirection x :=
    ((contDiff_slotForm.contDiffAt.sqrt (ne_of_gt hx)).inv (Real.sqrt_pos.2 hx).ne').smul
      (contDiff_fst.comp contDiff_snd).contDiffAt
  obtain ⟨C, hC, h⟩ := exists_lowActual_dilated (I := Unit) (E := ℝ) (F := fun _ _ ↦ 0) (D := 0)
    (fun _ ↦ contDiff_const) (fun _ n _ y ↦ by simp) (U := slotRegion) (Q := Q)
    (isOpen_lt continuous_const contDiff_slotForm.continuous) hQ
    (fun x hx ↦ show (0 : ℝ) < x.2.2 ^ 2 + ‖x.2.1‖ ^ 2 from zero_lt_one.trans_le hx.2) hΨ (fun _ y ξ ↦ by
      obtain ⟨h₁, h₂⟩ := bracket_mem ξ
      refine ⟨⟨rfl, h₁, h₂⟩, ?_⟩
      have hJ := japaneseBracket_pos ξ
      have h₃ : J ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
      change 1 ≤ (J ξ)⁻¹ ^ 2 + ‖(J ξ)⁻¹ • ξ‖ ^ 2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ.le), mul_pow, ← mul_one_add, ← h₃,
        ← mul_pow, inv_mul_cancel₀ hJ.ne', one_pow])
  refine ⟨C, hC, fun n hn y ξ ↦ ?_⟩
  simp only [slotDirection_eq]
  exact h () n hn y ξ

private theorem norm_jet_prodMk_le {G₁ G₂ G₃ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
    {f : G₁ → G₂} {g : G₁ → G₃} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {i : ℕ} {x : G₁} {N : ℝ}
    (h₁ : ‖iteratedFDeriv ℝ i f x‖ ≤ N) (h₂ : ‖iteratedFDeriv ℝ i g x‖ ≤ N) :
    ‖iteratedFDeriv ℝ i (fun x ↦ (f x, g x)) x‖ ≤ N := by
  rw [iteratedFDeriv_prodMk (n := i) (hf.of_le (by exact_mod_cast le_top)).contDiffAt
    (hg.of_le (by exact_mod_cast le_top)).contDiffAt le_rfl, ContinuousMultilinearMap.opNorm_prod]
  exact max_le h₁ h₂

private theorem norm_jet_fst_le {i : ℕ} (hi : 1 ≤ i) (x : Space × Space) :
    ‖iteratedFDeriv ℝ i (Prod.fst : Space × Space → Space) x‖ ≤ 1 := by
  obtain _ | _ | i := i
  · omega
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, fderiv_fst]
    exact ContinuousLinearMap.norm_fst_le ..
  · rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ (Prod.fst : Space × Space → Space) = fun _ ↦ .fst ℝ Space Space :=
      funext fun _ ↦ fderiv_fst
    rw [h, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
    exact zero_le_one

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- (8.8). A smooth function of a slow parameter in a compact set, of the position, of `ξ / ⟨ξ⟩` and
of the scaled frequency `H λ`, which vanishes outside the compact set `K` of positions and for
scaled frequencies beyond `Λ`, is a symbol of order zero. The constant is common to all metrics with
the given bounds, all scales and all parameters. -/
theorem exists_lowActual_slot_symbol [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K) (D Λ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    {T : Set E} (hT : IsCompact T) {F : E × Space × Space × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFK : ∀ x : E × Space × Space × ℝ, x.2.1 ∉ K → F x = 0)
    (hFΛ : ∀ x : E × Space × Space × ℝ, Λ < x.2.2.2 → F x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ → Space → Mat} {H : ℝ → ℝ} {φ : ℝ → E},
      VanishCloseLowActualField K y₀ D A → (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t y v⟫_ℝ) →
      (∀ t, 0 < H t) → Measurable H → Measurable φ → (∀ t, φ t ∈ T) →
      VanishCloseLowActualSymbol K y₀ 0 C
        fun t y ξ ↦ F (φ t, y, (J ξ)⁻¹ • ξ, H t * vanishCloseLowActualRoot (A t y) ξ) := by
  obtain ⟨R, hR, hroot⟩ := exists_lowActual_root_symbol K y₀ D hκ
  obtain ⟨N₀, hN₀, hdir⟩ := exists_slot_direction_le
  let S : Set (E × Space × Space × ℝ) := T ×ˢ K ×ˢ closedBall (0 : Space) 1 ×ˢ Icc (0 : ℝ) Λ
  have hS : IsCompact S := hT.prod (hK.prod ((isCompact_closedBall _ _).prod isCompact_Icc))
  have hb (n : ℕ) : ∃ B : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ n F x‖ ≤ B :=
    hS.exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose B hB using hb
  let B₀ := ∑ n ∈ Finset.range 15, max (B n) 0
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun n _ ↦ le_max_right _ _
  have hBn (n : ℕ) (hn : n ≤ 14) (x : E × Space × Space × ℝ) (hx : x ∈ S) :
      ‖iteratedFDeriv ℝ n F x‖ ≤ B₀ := ((hB n x hx).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (f := fun n ↦ max (B n) 0) (fun n _ ↦ le_max_right _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
  let m := √(min 1 κ)
  have hm : 0 < m := Real.sqrt_pos.2 (lt_min one_pos hκ)
  let N := max 1 (max N₀ (R * (Λ / m)))
  have hN : 1 ≤ N := le_max_left _ _
  refine ⟨(Nat.factorial 14 : ℝ) * B₀ * N ^ 14, by positivity, fun {A H φ} hA hE hH hHm hφm hφ ↦ ?_⟩
  have hRs := hroot hA hE
  have hre (t : ℝ) : ContDiff ℝ ∞ fun x : Space × Space ↦ vanishCloseLowActualRoot (A t x.1) x.2 :=
    Complex.reCLM.contDiff.comp (hRs.smooth t)
  have hrm : Measurable fun p : ℝ × Space × Space ↦ vanishCloseLowActualRoot (A p.1 p.2.1) p.2.2 :=
    Complex.measurable_re.comp hRs.measurable
  have hJs : ContDiff ℝ ∞ fun ξ : Space ↦ (J ξ)⁻¹ • ξ :=
    ((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun ξ ↦ by positivity)).inv
      (fun ξ ↦ (japaneseBracket_pos ξ).ne') |>.smul contDiff_id
  refine ⟨fun t ↦ hF.comp (contDiff_const.prodMk (contDiff_fst.prodMk ((hJs.comp contDiff_snd).prodMk
    (contDiff_const.mul (hre t))))), hF.continuous.measurable.comp ((hφm.comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk ((hJs.continuous.measurable.comp measurable_snd.snd).prodMk
        ((hHm.comp measurable_fst).mul hrm)))), fun t y hy ↦ ?_, fun t n hn y ξ ↦ ?_⟩
  · funext ξ
    rw [hFK _ hy, hFK _ hy₀]
  have hJ := japaneseBracket_pos ξ
  rw [Real.rpow_zero, mul_one]
  let g (x : Space × Space) : ℝ := H t * vanishCloseLowActualRoot (A t x.1) (J ξ • x.2)
  let d (x : Space × Space) : Space := (J (J ξ • x.2))⁻¹ • (J ξ • x.2)
  let f (x : Space × Space) : E × Space × Space × ℝ := (φ t, x.1, d x, g x)
  have hsm : ContDiff ℝ ∞ fun x : Space × Space ↦
      vanishCloseLowActualRoot (A t x.1) (J ξ • x.2) :=
    (hre t).comp (contDiff_fst.prodMk (contDiff_snd.const_smul (J ξ)))
  have hgs : ContDiff ℝ ∞ g := contDiff_const.mul hsm
  have hds : ContDiff ℝ ∞ d := hJs.comp (contDiff_snd.const_smul (J ξ))
  have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk (contDiff_fst.prodMk (hds.prodMk hgs))
  let e : Space × Space := (y, (J ξ)⁻¹ • ξ)
  have hg₀ : g e = H t * vanishCloseLowActualRoot (A t y) ξ := by
    dsimp only [g, e]
    rw [smul_inv_smul₀ hJ.ne']
  have hd₀ : d e = (J ξ)⁻¹ • ξ := by
    dsimp only [d, e]
    rw [smul_inv_smul₀ hJ.ne']
  change ‖iteratedFDeriv ℝ n (F ∘ f) e‖ ≤ _
  have hzero (h : ∀ᶠ x in 𝓝 e, F (f x) = 0) : ‖iteratedFDeriv ℝ n (F ∘ f) e‖ ≤
      (Nat.factorial 14 : ℝ) * B₀ * N ^ 14 := by
    have he : F ∘ f =ᶠ[𝓝 e] fun _ ↦ 0 := h
    have hz : iteratedFDeriv ℝ n (fun _ : Space × Space ↦ (0 : ℂ)) e = 0 := by simp
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, hz, norm_zero]
    positivity
  by_cases hyK : y ∈ K
  swap
  · exact hzero ((continuous_fst.continuousAt.eventually
      (hK.isClosed.isOpen_compl.mem_nhds hyK)).mono fun x hx ↦ hFK _ hx)
  rcases lt_or_ge Λ (g e) with h | h
  · exact hzero ((hgs.continuous.continuousAt.eventually (lt_mem_nhds h)).mono fun x hx ↦ hFΛ _ hx)
  have hHJ : H t * J ξ ≤ Λ / m := by
    rw [le_div_iff₀ hm]
    have h₁ := mul_le_mul_of_nonneg_left
      (mul_bracket_le_vanishCloseLowActualRoot hκ.le (hE t y) ξ) (hH t).le
    rw [hg₀] at h
    linarith only [h, h₁]
  have hmem : f e ∈ S := by
    refine ⟨hφ t, hyK, ?_, ?_, h⟩
    · change d e ∈ _
      rw [hd₀]
      exact (bracket_mem ξ).1
    · change 0 ≤ g e
      rw [hg₀]
      exact (mul_pos (hH t) (vanishCloseLowActualRoot_pos hκ (hE t y) ξ)).le
  have hle {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Space × Space → G}
      (hg : ContDiff ℝ ∞ g) (i : ℕ) : ContDiffAt ℝ i g e :=
    (hg.of_le (by exact_mod_cast le_top)).contDiffAt
  have hjet (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : ‖iteratedFDeriv ℝ i f e‖ ≤ N ^ i := by
    have hNi : N ≤ N ^ i := le_self_pow₀ hN (Nat.one_le_iff_ne_zero.1 hi)
    have h₀ : ‖iteratedFDeriv ℝ i (fun _ : Space × Space ↦ φ t) e‖ ≤ N := by
      rw [iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.1 hi), Pi.zero_apply, norm_zero]
      exact zero_le_one.trans hN
    have h₁ : ‖iteratedFDeriv ℝ i (Prod.fst : Space × Space → Space) e‖ ≤ N :=
      (norm_jet_fst_le hi e).trans hN
    have h₂ : ‖iteratedFDeriv ℝ i d e‖ ≤ N :=
      (hdir i (hin.trans hn) y ξ).trans ((le_max_left _ _).trans (le_max_right _ _))
    have h₃ : ‖iteratedFDeriv ℝ i g e‖ ≤ N := by
      have h₁ := hRs.jets t i (hin.trans hn) y ξ
      rw [Real.rpow_one] at h₁
      have h₂ : ‖iteratedFDeriv ℝ i (fun x : Space × Space ↦
          vanishCloseLowActualRoot (A t x.1) (J ξ • x.2)) e‖ ≤ R * J ξ := by
        refine le_trans (le_of_eq ?_) h₁
        exact (LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
          (f := fun x : Space × Space ↦ vanishCloseLowActualRoot (A t x.1) (J ξ • x.2))
          hsm.contDiffAt (by exact_mod_cast le_top)).symm
      change ‖iteratedFDeriv ℝ i (fun x : Space × Space ↦
        H t • vanishCloseLowActualRoot (A t x.1) (J ξ • x.2)) e‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (hle hsm i), norm_smul, Real.norm_of_nonneg (hH t).le]
      calc _ ≤ H t * (R * J ξ) := mul_le_mul_of_nonneg_left h₂ (hH t).le
        _ = R * (H t * J ξ) := by ring
        _ ≤ R * (Λ / m) := mul_le_mul_of_nonneg_left hHJ hR
        _ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    exact (norm_jet_prodMk_le contDiff_const (contDiff_fst.prodMk (hds.prodMk hgs)) h₀
      (norm_jet_prodMk_le contDiff_fst (hds.prodMk hgs) h₁
        (norm_jet_prodMk_le hds hgs h₂ h₃))).trans hNi
  refine (norm_iteratedFDeriv_comp_le hF hf (by exact_mod_cast le_top) _
    (fun i hi ↦ hBn i (hi.trans hn) _ hmem) hjet).trans ?_
  gcongr

end NLW
