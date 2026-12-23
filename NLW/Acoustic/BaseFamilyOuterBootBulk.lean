module

public import NLW.Acoustic.BaseFamilyOuterBootDensity
public import NLW.Angular.OutgoingReach

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds in the outgoing energy inequality

Section 4.4, the bound (4.30) before integration, and the sign of the lateral flux after (4.22). The
transport and reaction form is of order `ε` by the choice of the energy correction, and the
exponential weight costs the same as the flux.
-/

public section

namespace NLW

open scoped BigOperators

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Euclidean length of a differentiated velocity. -/
@[expose] noncomputable def bootLen (u : ι → ℝ) : ℝ := √(∑ i, u i ^ 2)

/-- Euclidean length of a differentiated gradient with two components. -/
@[expose] noncomputable def bootLen₂ (P : Fin 2 → ι → ℝ) : ℝ := √(∑ v, ∑ i, P v i ^ 2)

theorem bootLen_nonneg (u : ι → ℝ) : 0 ≤ bootLen u := Real.sqrt_nonneg _

theorem bootLen₂_nonneg (P : Fin 2 → ι → ℝ) : 0 ≤ bootLen₂ P := Real.sqrt_nonneg _

theorem sq_bootLen (u : ι → ℝ) : bootLen u ^ 2 = ∑ i, u i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem sq_bootLen₂ (P : Fin 2 → ι → ℝ) : bootLen₂ P ^ 2 = ∑ v, ∑ i, P v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem bootLen_le_bootLen₂ (P : Fin 2 → ι → ℝ) (v : Fin 2) : bootLen (P v) ≤ bootLen₂ P :=
  Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun v ↦ ∑ i, P v i ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v))

/-- The constant in the pointwise energy inequality. It depends only on the
coefficient bound, the number of differentiated fields and of coordinates. -/
@[expose] def bootBulkConstant (n k c : ℝ) : ℝ :=
  c + 8 * (n * c) + 4 * (k * (n * c ^ 2 * (c + 1))) + 4 * (k * (n * c ^ 2))

/-- Section 4.4, (4.30) before integration: the weighted time derivative and divergence of the
corrected density. Only the reaction form is required to be of order `ε`; every other coefficient
has a bound of order one after the powers of `ε` displayed here are extracted. -/
theorem boot_density_bulk_le {ε A As d m t c ρ : ℝ} {T dT dd ρx : J → ℝ} {η : J → Fin 2 → ℝ}
    {S Ss R : ι → ι → ℝ} {DS : J → ι → ι → ℝ} {W Wt F : ι → ℝ} {DW : J → ι → ℝ}
    {P Pt H : Fin 2 → ι → ℝ} {DP : J → Fin 2 → ι → ℝ}
    (h₁ : ∀ i, A * Wt i + ∑ j, T j * DW j i + d / (2 * ε) * ∑ j, ∑ v, η j v * DP j v i +
      (m * As * W i + ∑ k, R i k * W k) = F i)
    (h₂ : ∀ v i, Pt v i + d / (2 * ε) * ∑ j, η j v * DW j i = H v i)
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hAt : A ≤ 3 * t)
    (hS : ∀ i k, |S i k| ≤ c) (hSs : ∀ i k, |Ss i k| ≤ c) (hη : ∀ j v, |η j v| ≤ c)
    (hdd : ∀ j, |dd j / ε| ≤ c) (hDS : ∀ j i k, |d / ε * DS j i k| ≤ c)
    (hR : bootReactionForm T dT S DS R W ≤ c * ε * bootLen W ^ 2)
    (hρT : ∀ j, |ρx j * T j| ≤ c * ε * ρ) (hρη : ∀ j v, |ρx j * (d / ε * η j v)| ≤ c * ρ) :
    ρ * bootDensityTime A As S Ss W Wt P Pt +
        ∑ j, (ρx j * bootFlux ε (T j) d (η j) S W P +
          ρ * bootFluxSpace ε (T j) (dT j) d (dd j) (η j) S (DS j) W (DW j) P (DP j)) ≤
      ρ * ((1 - 2 * m) * (As * bootForm S W W) +
        bootBulkConstant (Fintype.card ι) (Fintype.card J) c *
          (t * bootLen W ^ 2 + bootLen₂ P ^ 2 + bootLen W * bootLen₂ P + ε * bootLen W ^ 2 +
            bootLen W * bootLen F + bootLen₂ P * bootLen₂ H)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set k : ℝ := (Fintype.card J : ℝ)
  set w := bootLen W
  set p := bootLen₂ P
  set f := bootLen F
  set h := bootLen₂ H
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hw : 0 ≤ w := bootLen_nonneg _
  have hp : 0 ≤ p := bootLen₂_nonneg _
  have hf : 0 ≤ f := bootLen_nonneg _
  have hh : 0 ≤ h := bootLen₂_nonneg _
  have hnc : 0 ≤ n * c := mul_nonneg hn hc
  have ht : 0 ≤ t := by linarith only [hA, hAt]
  have hform {M : ι → ι → ℝ} (hM : ∀ i k, |M i k| ≤ c) (u v : ι → ℝ) :
      |bootForm M u v| ≤ n * c * (bootLen u * bootLen v) := abs_bootForm_le hc hM u v
  have hsum₂ {g : J → Fin 2 → ℝ} {B : ℝ} (hg : ∀ j v, |g j v| ≤ B) :
      ∑ j, ∑ v, g j v ≤ k * (2 * B) := by
    calc
      _ ≤ ∑ _j : J, ∑ _v : Fin 2, B :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun v _ ↦ (le_abs_self _).trans (hg j v)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
        push_cast
        ring
  have hbal := boot_density_balance (Ss := Ss) (dT := dT) (dd := dd) (DS := DS)
    (S := S) (P := P) h₁ h₂
  have b₁ : A * bootForm Ss W W ≤ 3 * (n * c) * (t * w ^ 2) := by
    calc
      _ ≤ A * (n * c * (w * w)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hform hSs W W)) hA
      _ ≤ (3 * t) * (n * c * (w * w)) := mul_le_mul_of_nonneg_right hAt (by positivity)
      _ = _ := by ring
  have b₂ : (∑ v, bootForm Ss (P v) (P v)) ≤ (n * c) * p ^ 2 := by
    calc
      _ ≤ ∑ v, n * c * bootLen (P v) ^ 2 := Finset.sum_le_sum fun v _ ↦ by
        rw [pow_two]
        exact (le_abs_self _).trans (hform hSs _ _)
      _ = _ := by
        rw [← Finset.mul_sum]
        simp only [sq_bootLen, p, sq_bootLen₂]
  have b₃ : (∑ j, ∑ v, η j v * (dd j / ε * bootForm S W (P v) +
      d / ε * bootForm (DS j) W (P v))) ≤ k * (2 * ((n * c ^ 2 * (c + 1)) * (w * p))) := by
    refine hsum₂ fun j v ↦ ?_
    have hv := mul_le_mul_of_nonneg_left (bootLen_le_bootLen₂ P v) hw
    have g₁ : |dd j / ε * bootForm S W (P v)| ≤ c * (n * c * (w * p)) := by
      rw [abs_mul]
      exact mul_le_mul (hdd j) ((hform hS W (P v)).trans (mul_le_mul_of_nonneg_left hv hnc))
        (abs_nonneg _) hc
    have g₂ : |d / ε * bootForm (DS j) W (P v)| ≤ n * c * (w * p) := by
      have e : d / ε * bootForm (DS j) W (P v) =
          bootForm (fun i k ↦ d / ε * DS j i k) W (P v) := by
        simp only [bootForm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [e]
      exact (hform (hDS j) W (P v)).trans (mul_le_mul_of_nonneg_left hv hnc)
    rw [abs_mul]
    calc
      _ ≤ c * (c * (n * c * (w * p)) + n * c * (w * p)) :=
        mul_le_mul (hη j v) ((abs_add_le _ _).trans (add_le_add g₁ g₂)) (abs_nonneg _) hc
      _ = _ := by ring
  have b₄ : bootForm S W F ≤ n * c * (w * f) := (le_abs_self _).trans (hform hS W F)
  have b₅ : (∑ v, bootForm S (P v) (H v)) ≤ 2 * (n * c * (p * h)) := by
    calc
      _ ≤ ∑ _v : Fin 2, n * c * (p * h) := Finset.sum_le_sum fun v _ ↦
        ((le_abs_self _).trans (hform hS _ _)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (bootLen_le_bootLen₂ P v) (bootLen_le_bootLen₂ H v)
            (bootLen_nonneg _) hp) hnc)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have b₆ : (∑ j, ρx j * bootFlux ε (T j) d (η j) S W P) ≤
      ρ * (k * (n * c ^ 2) * (ε * w ^ 2) + 2 * (k * (n * c ^ 2)) * (w * p)) := by
    calc
      _ ≤ ∑ _j : J, ρ * (n * c ^ 2 * (ε * w ^ 2) + 2 * (n * c ^ 2 * (w * p))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have g₁ : ρx j * T j * bootForm S W W ≤ (c * ε * ρ) * (n * c * (w * w)) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul (hρT j) (hform hS W W) (abs_nonneg _) (by positivity)
        have g₂ (v : Fin 2) : ρx j * (d / ε * η j v) * bootForm S W (P v) ≤
            (c * ρ) * (n * c * (w * p)) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul (hρη j v) ((hform hS W (P v)).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (bootLen_le_bootLen₂ P v) hw) hnc))
            (abs_nonneg _) (by positivity)
        have g₃ := g₂ 0
        have g₄ := g₂ 1
        simp only [bootFlux, Fin.sum_univ_two]
        linarith only [g₁, g₃, g₄]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hsplit : ρ * bootDensityTime A As S Ss W Wt P Pt +
      ∑ j, (ρx j * bootFlux ε (T j) d (η j) S W P +
        ρ * bootFluxSpace ε (T j) (dT j) d (dd j) (η j) S (DS j) W (DW j) P (DP j)) =
      (∑ j, ρx j * bootFlux ε (T j) d (η j) S W P) + ρ * (bootDensityTime A As S Ss W Wt P Pt +
        ∑ j, bootFluxSpace ε (T j) (dT j) d (dd j) (η j) S (DS j) W (DW j) P (DP j)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit, hbal]
  refine (add_le_add b₆ (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add (le_refl ((1 - 2 * m) * (As * bootForm S W W)))
      hR) (add_le_add b₁ b₂)) b₃) (mul_le_mul_of_nonneg_left (add_le_add b₄ b₅)
        (by norm_num : (0 : ℝ) ≤ 2))) hρ)).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  have a₁ : 0 ≤ t * w ^ 2 := by positivity
  have a₂ : 0 ≤ p ^ 2 := sq_nonneg _
  have a₃ : 0 ≤ w * p := mul_nonneg hw hp
  have a₄ : 0 ≤ ε * w ^ 2 := by positivity
  have a₅ : 0 ≤ w * f := mul_nonneg hw hf
  have a₆ : 0 ≤ p * h := mul_nonneg hp hh
  have k₁ : 0 ≤ k * (n * c ^ 2 * (c + 1)) := by positivity
  have k₂ : 0 ≤ k * (n * c ^ 2) := by positivity
  have r₁ : 3 * (n * c) ≤ bootBulkConstant n k c := by
    unfold bootBulkConstant; linarith only [hc, hnc, k₁, k₂]
  have r₂ : n * c ≤ bootBulkConstant n k c := by
    unfold bootBulkConstant; linarith only [hc, hnc, k₁, k₂]
  have r₃ : 2 * (k * (n * c ^ 2 * (c + 1))) + 2 * (k * (n * c ^ 2)) ≤ bootBulkConstant n k c := by
    unfold bootBulkConstant; linarith only [hc, hnc, k₁, k₂]
  have r₄ : c + k * (n * c ^ 2) ≤ bootBulkConstant n k c := by
    unfold bootBulkConstant; linarith only [hc, hnc, k₁, k₂]
  have r₅ : 2 * (n * c) ≤ bootBulkConstant n k c := by
    unfold bootBulkConstant; linarith only [hc, hnc, k₁, k₂]
  have r₆ : 4 * (n * c) ≤ bootBulkConstant n k c := by
    unfold bootBulkConstant; linarith only [hc, hnc, k₁, k₂]
  have s₁ := mul_le_mul_of_nonneg_right r₁ a₁
  have s₂ := mul_le_mul_of_nonneg_right r₂ a₂
  have s₃ := mul_le_mul_of_nonneg_right r₃ a₃
  have s₄ := mul_le_mul_of_nonneg_right r₄ a₄
  have s₅ := mul_le_mul_of_nonneg_right r₅ a₅
  have s₆ := mul_le_mul_of_nonneg_right r₆ a₆
  linarith only [s₁, s₂, s₃, s₄, s₅, s₆]

/-- Section 4.4, Domains: the flux through the slow normal `hx` is at most the reach speed times the
corrected density. Assumed: `t / 3 ≤ A`, the matrix `S` is symmetric and nonnegative, the normal
component of the slow transport is at most `K ε` with `3 K ≤ C` and `4 ≤ C`, and the `d /
ε`-weighted contraction of the lifted normal has Euclidean length at most two. -/
theorem boot_flux_le_reachSpeed {C ε t A K d : ℝ} {T hx : J → ℝ} {η : J → Fin 2 → ℝ}
    {S : ι → ι → ℝ} {W : ι → ℝ} {P : Fin 2 → ι → ℝ}
    (hC : 4 ≤ C) (hCK : 3 * K ≤ C) (hε : 0 < ε) (ht : 0 < t) (hA : t / 3 ≤ A)
    (hS : ∀ i k, S i k = S k i) (hpos : ∀ u : ι → ℝ, 0 ≤ bootForm S u u)
    (hT : ∑ j, hx j * T j ≤ K * ε)
    (hν : ∑ v, (∑ j, hx j * (d / ε * η j v)) ^ 2 ≤ 4) :
    ∑ j, hx j * bootFlux ε (T j) d (η j) S W P ≤
      outgoingReachSpeed C ε t * bootDensity A S W P := by
  let β (v : Fin 2) := ∑ j, hx j * (d / ε * η j v)
  let g := bootForm S W W
  let g₂ (v : Fin 2) := bootForm S (P v) (P v)
  have hg : 0 ≤ g := hpos W
  have hg₂ (v : Fin 2) : 0 ≤ g₂ v := hpos (P v)
  have hs := Real.sqrt_pos.2 ht
  have hss := Real.sq_sqrt ht.le
  have hflux : ∑ j, hx j * bootFlux ε (T j) d (η j) S W P =
      (∑ j, hx j * T j) * g + ∑ v, β v * bootForm S W (P v) := by
    simp only [β, Fin.sum_univ_two, Finset.sum_mul, ← Finset.sum_add_distrib, bootFlux]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [g]; ring
  -- Young's inequality with the time weight.
  have hyoung (v : Fin 2) : √t * (β v * bootForm S W (P v)) ≤
      t * β v ^ 2 / 8 * g + 2 * g₂ v := by
    have h := hpos ((√t * β v) • W + (-4 : ℝ) • P v)
    have e : bootForm S ((√t * β v) • W + (-4 : ℝ) • P v)
        ((√t * β v) • W + (-4 : ℝ) • P v) =
        t * β v ^ 2 * g - 8 * (√t * (β v * bootForm S W (P v))) + 16 * g₂ v := by
      rw [bootForm_add_right, bootForm_smul_right, bootForm_smul_right,
        bootForm_comm hS _ W, bootForm_comm hS _ (P v), bootForm_add_right, bootForm_add_right,
        bootForm_smul_right, bootForm_smul_right, bootForm_smul_right, bootForm_smul_right,
        bootForm_comm hS (P v) W]
      simp only [g, g₂]
      linear_combination (β v ^ 2 * bootForm S W W) * hss
    rw [e] at h
    linarith only [h]
  have hcross : √t * ∑ v, β v * bootForm S W (P v) ≤ 2 * (A * g + ∑ v, g₂ v) := by
    have h0 := hyoung 0
    have h1 := hyoung 1
    rw [Fin.sum_univ_two] at hν ⊢
    rw [Fin.sum_univ_two]
    have hb := mul_le_mul_of_nonneg_right hν (mul_nonneg ht.le hg)
    have hAg := mul_le_mul_of_nonneg_right hA hg
    change (β 0 ^ 2 + β 1 ^ 2) * (t * g) ≤ 4 * (t * g) at hb
    linarith only [h0, h1, hb, hAg, mul_nonneg ht.le hg]
  have hP : 0 ≤ ∑ v, g₂ v := Finset.sum_nonneg fun v _ ↦ hg₂ v
  have hAp : 0 ≤ A := (by positivity : 0 ≤ t / 3).trans hA
  have hE : 0 ≤ A * g + ∑ v, g₂ v := add_nonneg (mul_nonneg hAp hg) hP
  have hcross' : (∑ v, β v * bootForm S W (P v)) ≤ 2 / √t * (A * g + ∑ v, g₂ v) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith only [hcross]
  have hdiag : (∑ j, hx j * T j) * g ≤ C * (ε / t) * (A * g + ∑ v, g₂ v) := by
    have h1 := mul_le_mul_of_nonneg_right hT hg
    have h2 : C * ε / 3 * g ≤ C * (ε / t) * (A * g) := by
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hg)
        (show 0 ≤ C * (ε / t) by have : 0 ≤ C := by linarith only [hC]
                                 positivity)
      calc
        _ = C * (ε / t) * (t / 3 * g) := by field_simp
        _ ≤ _ := h3
    have h4 := mul_le_mul_of_nonneg_right hCK (mul_nonneg hε.le hg)
    have h5 : 0 ≤ C * (ε / t) * ∑ v, g₂ v := by
      have : 0 ≤ C := by linarith only [hC]
      positivity
    linarith only [h1, h2, h4, h5]
  have hspeed : 2 / √t ≤ C * (1 / (2 * √t)) := by
    rw [mul_one_div, div_le_div_iff₀ hs (by positivity)]
    have := mul_le_mul_of_nonneg_right hC hs.le
    linarith only [this]
  have hfin := mul_le_mul_of_nonneg_right hspeed hE
  rw [hflux]
  change _ ≤ C * (1 / (2 * √t) + ε / t) * (A * g + ∑ v, g₂ v)
  linarith only [hdiag, hcross', hfin]

end NLW
