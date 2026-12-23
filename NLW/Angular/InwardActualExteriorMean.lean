module

public import NLW.Angular.InwardExteriorCorrectedSign
public import NLW.Angular.InwardSelectedCollarTrace

import all NLW.Angular.InwardExteriorCorrectedSign
import all NLW.Angular.InwardRadialTaper
import all NLW.Angular.InwardSlowEvaluatedRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import all NLW.Angular.FrameBounds
import all NLW.Angular.InwardGraphJetBudget
import NLW.Angular.ConeSurface
import NLW.Angular.GlobalFirstSource
import NLW.Angular.InwardLogHeat
import NLW.Angular.SlowSource
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exterior estimates for the inward graph -/

public section

open Set Filter
open scoped ContDiff Topology BigOperators

namespace NLW
namespace InwardSequenceStage

open SlowProfile

local notation "Plane" => ℝ × ℝ

/-- The heat defect on the closed angular annulus remains small after radial
tapering, uniformly over the transition and both plateaux. -/
theorem exists_acousticModelGraphRhs_sphereSlow_sub_exterior_annulus_mixedJet_le_of_one_le
    {ι : Type*} {a ε D D₁ J d : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ)
    (p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (ha : ∀ u, 0 ≤ a u) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hS : ∀ u k, (tsupport ((P u).envelope k)).Nonempty)
    (hbound : ∀ n q b s : ℕ, ∃ B ≥ (0 : ℝ),
      (∀ r ≤ M, ∀ u k j, j ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ q, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          ((S u r).fast () k j).jetSeminorm l w z ≤ B * D₁ u ^ (8 * j)) ∧
      (∀ r ≤ M, ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere,
          |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
            (fun s ↦ ((S u r).slow () j).value (s, x)) (Ici (a u)) t) y| ≤
            B * D₁ u ^ (8 * j + 2) / (1 + t / D₁ u ^ 2) ^ b))
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hfirst : ∀ u r, r ≤ M → SolvesInwardSphericalHeat (J u)
      (inwardStepHeatSource (P u) (incidentLabels hN hΛ) c ℓ 2
        ((S u r).fast ()) ((S u r).slow ())) ((S u r).slow () 0))
    (n L : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ k (κ : Ici (a u)) (y : UnitSphere),
      3 * D u ≤ dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) →
      dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) ≤ 4 * D u →
      ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ L →
      ∀ (K L₀ δ : ℝ), 1 ≤ K →
      ∀ (Ω : Plane) (Gb : ℝ → ℝ) (t : ℝ),
        |inwardSlowMixedJet (a u) (J u) n w (fun s z ↦
          acousticModelGraphRhs (J u) L₀ δ
            (inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).sphereSlow (P u) r (ε u))) t s z -
          exteriorSlowModelRhs (P u) (S u r) c ℓ r (ε u) K L₀ δ Gb s z) κ y| ≤
            C * ε u ^ (q + 2) := by
  classical
  choose C hC hdefect using fun l : ℕ ↦ exists_inward_heat_defect_annulus_le_rpow
    P (incidentLabels hN hΛ) c ℓ S ha hε hε₁ hD hD₁ hscale hJ hS hbound l L q
  obtain ⟨B, hB, hcutoff⟩ := exists_bound_cutoff_difference n
  let C₀ := ∑ l ∈ Finset.range (n + 1), C l
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun l _ ↦ hC l
  refine ⟨(2 : ℝ) ^ n * (B + 1) * (2 * (M + 1 : ℕ) * C₀), by positivity, ?_⟩
  intro u r hr k κ y hlo hhi w hw K L₀ δ hK Ω Gb t
  let F := (S u r).fast ()
  let H := (S u r).slow ()
  let Hc := fun j ↦ Complex.ofRealCLM ∘ (H j).value
  let A := incidentLabels hN hΛ
  let f (j : ℕ) (z : ℝ × Space) :=
    inwardStepHeatSource (P u) A c ℓ (j + 2) F H z.1 z.2 -
      (inwardSlowHeatSource (a u) c ℓ Hc (j + 2) z.1 z.2).re
  have hH (j : ℕ) : ContDiffOn ℝ ∞ (Hc j) (Ici (a u) ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth
  have hf (j : ℕ) : ContDiffOn ℝ ∞ (f j) (Ici (a u) ×ˢ univ) := by
    apply ContDiffOn.sub
    · exact Complex.reCLM.contDiff.comp_contDiffOn
        (contDiffOn_inwardPacketHeatSourceAmbient A.P A.d Λ c ℓ Hc hH F (P u).centers
          (P u).taper_pos (P u).taper_lt (P u).chart_pos (P u).chart_lt (P u).chart_inside (j + 2))
    · exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_inwardSlowHeatSource c ℓ hH (j + 2))
  let b (j : ℕ) := -2 * ε u ^ (j + 2)
  let G (s : ℝ) (z : UnitSphere) := ∑ j ∈ Finset.range (r + 1), b j * f j (s, z)
  let χ (s : ℝ) := inwardRadialCutoff (s / K)
  let g (s : ℝ) := scaledSphereWord (J u) w (G s) y
  have hg : ContDiffOn ℝ ∞ g (Ici (a u)) :=
    contDiffOn_inward_scaledSphereWord (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hf j)) w y
  have hχ : ContDiff ℝ ∞ χ := contDiff_inwardRadialCutoff.comp (contDiff_id.div_const K)
  have he : EqOn (fun s ↦ scaledSphereWord (J u) w (fun z ↦
      acousticModelGraphRhs (J u) L₀ δ
        (inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).sphereSlow (P u) r (ε u))) t s z -
          exteriorSlowModelRhs (P u) (S u r) c ℓ r (ε u) K L₀ δ Gb s z) y)
      (χ * g) (Ici (a u)) := by
    intro s hs
    change scaledSphereWord (J u) w _ y = χ s * g s
    rw [← congrFun (scaledSphereWord_const_mul (J u) w (χ s) (G s)) y]
    congr 2
    funext z
    rw [(hist u).acousticModelGraphRhs_sphereSlow_sub_exterior_eq_heat_defect (P u) hr
      (hfirst u r hr) (ε u) K L₀ δ Ω Gb t ⟨s, hs⟩ z]
    dsimp only [χ, G, b]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [f, Hc, Function.comp_def, Complex.ofRealCLM_apply, A, F, H]
      ring
  have hχj (l : ℕ) (hl : l ≤ n) :
      |iteratedDerivWithin l χ (Ici (a u)) κ| ≤ B + 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (a u))
      (hχ.contDiffAt.of_le (by simp)) κ.property]
    by_cases h : l = 0
    · subst l
      rw [iteratedDeriv_zero]
      change |inwardRadialCutoff ((κ : ℝ) / K)| ≤ B + 1
      unfold inwardRadialCutoff
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (Real.smoothTransition.le_one _).trans (by linarith)
    let f₀ (s : ℝ) := inwardRadialCutoff s - 1
    have hf₀ : ContDiff ℝ ∞ f₀ := contDiff_inwardRadialCutoff.sub contDiff_const
    have heq : χ = (fun s ↦ f₀ (K⁻¹ * s)) + (fun _ ↦ 1) := by
      funext s
      simp only [χ, Pi.add_apply, f₀, sub_add_cancel, div_eq_mul_inv, mul_comm s]
    have hf₁ : ContDiff ℝ ∞ (fun s ↦ f₀ (K⁻¹ * s)) :=
      hf₀.comp (contDiff_const.mul contDiff_id)
    rw [heq, iteratedDeriv_add (hf₁.contDiffAt.of_le (by simp))
      contDiffAt_const, iteratedDeriv_const, ite_eq_right h, add_zero,
      iteratedDeriv_comp_const_mul (hf₀.of_le (by simp)) K⁻¹, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) _)]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
      (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hK))).trans
      (hcutoff l hl _)).trans (le_add_of_nonneg_right zero_le_one)
  have hgj (l : ℕ) (hl : l ≤ n) :
      |iteratedDerivWithin l g (Ici (a u)) κ| ≤ 2 * (M + 1 : ℕ) * C₀ * ε u ^ (q + 2) := by
    change |inwardSlowMixedJet (a u) (J u) l w G κ y| ≤ _
    rw [slow_mixed_jet_sum (Finset.range (r + 1))
      (F := fun j z ↦ b j * f j z) (fun j _ ↦ contDiffOn_const.mul (hf j)) κ.property]
    simp only [inwardSlowMixedJet, scaledSphereWord_const_mul, iteratedDerivWithin_const_mul_field]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range (r + 1), 2 * ε u ^ 2 * (C₀ * ε u ^ q) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjr : j ≤ r := Finset.mem_range_succ_iff.mp hj
        have hd := (hdefect l r hr (j + 2) (by omega) (by omega) u k κ y hlo hhi w hw).trans
          (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ ↦ hC l)
            (Finset.mem_range_succ_iff.mpr hl)) (Real.rpow_nonneg (hε u).le _))
        rw [abs_mul]
        apply mul_le_mul _ hd (abs_nonneg _) (by positivity)
        dsimp only [b]
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (pow_nonneg (hε u).le _), pow_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (sq_nonneg (ε u)) (pow_le_one₀ (hε u).le (hε₁ u)))
          (by norm_num)
      _ = (r + 1 : ℕ) * (2 * ε u ^ 2 * (C₀ * ε u ^ q)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (M + 1 : ℕ) * (2 * ε u ^ 2 * (C₀ * ε u ^ q)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hr))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg hC₀ (Real.rpow_nonneg (hε u).le _)))
      _ = _ := by rw [Real.rpow_add (hε u), Real.rpow_two]; ring
  unfold inwardSlowMixedJet
  rw [iteratedDerivWithin_congr he κ.property,
    iteratedDerivWithin_mul κ.property (uniqueDiffOn_Ici (a u))
      (hχ.contDiffWithinAt.of_le (by simp)) ((hg κ κ.property).of_le (by simp))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) *
        ((B + 1) * (2 * (M + 1 : ℕ) * C₀ * ε u ^ (q + 2))) := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hχj l (Finset.mem_range_succ_iff.mp hl)) (hgj (n - l) (Nat.sub_le _ _))
          (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- The tapered annular heat defect also controls the mixed ambient
Fréchet derivatives in physical radial and spatial units. -/
theorem exists_acousticModelGraphRhs_sphereSlow_sub_exterior_annulus_physicalJet_le_of_one_le
    {ι : Type*} {a ε D D₁ J d : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ)
    (p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (ha : ∀ u, 0 ≤ a u) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hS : ∀ u k, (tsupport ((P u).envelope k)).Nonempty)
    (hbound : ∀ n q b s : ℕ, ∃ B ≥ (0 : ℝ),
      (∀ r ≤ M, ∀ u k j, j ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ q, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          ((S u r).fast () k j).jetSeminorm l w z ≤ B * D₁ u ^ (8 * j)) ∧
      (∀ r ≤ M, ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere,
          |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
            (fun s ↦ ((S u r).slow () j).value (s, x)) (Ici (a u)) t) y| ≤
            B * D₁ u ^ (8 * j + 2) / (1 + t / D₁ u ^ 2) ^ b))
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hfirst : ∀ u r, r ≤ M → SolvesInwardSphericalHeat (J u)
      (inwardStepHeatSource (P u) (incidentLabels hN hΛ) c ℓ 2
        ((S u r).fast ()) ((S u r).slow ())) ((S u r).slow () 0))
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ k (κ : Ici (a u)) (y : UnitSphere),
      3 * D u ≤ dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) →
      dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) ≤ 4 * D u →
      ∀ (K L δ : ℝ), 1 ≤ K →
      ∀ (Ω : Plane) (Gb : ℝ → ℝ) (t : ℝ),
        ‖iteratedFDerivWithin ℝ n (fun z : ℝ × Space ↦
          let x := sphereNormalize ((J u)⁻¹ • z.2)
          acousticModelGraphRhs (J u) L δ
            (inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).sphereSlow (P u) r (ε u))) t z.1 x -
          exteriorSlowModelRhs (P u) (S u r) c ℓ r (ε u) K L δ Gb z.1 x)
          (Ici (a u) ×ˢ univ) (κ, J u • (y : Space))‖ ≤ C * ε u ^ (q + 2) := by
  classical
  choose C hC hc using fun m : ℕ ↦ exists_acousticModelGraphRhs_sphereSlow_sub_exterior_annulus_mixedJet_le_of_one_le
    P hN hΛ c ℓ p S ha hε hε₁ hD hD₁ hscale hJ hS hbound hist hfirst m n q
  obtain ⟨A, hA, hnorm⟩ := slowNormal_add_jet_bound n
  let C₀ := ∑ m ∈ Finset.range (n + 1), C m
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun m _ ↦ hC m
  refine ⟨A * C₀, mul_nonneg hA hC₀, ?_⟩
  intro u r hr k κ y hlo hhi K L δ hK Ω Gb t
  let F := (S u r).fast ()
  let H := (S u r).slow ()
  let Hc := fun j ↦ Complex.ofRealCLM ∘ (H j).value
  let lab := incidentLabels hN hΛ
  let f (j : ℕ) (z : ℝ × Space) :=
    inwardStepHeatSource (P u) lab c ℓ (j + 2) F H z.1 z.2 -
      (inwardSlowHeatSource (a u) c ℓ Hc (j + 2) z.1 z.2).re
  let Df (s : ℝ) (x : UnitSphere) :=
    acousticModelGraphRhs (J u) L δ
      (inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).sphereSlow (P u) r (ε u))) t s x -
    exteriorSlowModelRhs (P u) (S u r) c ℓ r (ε u) K L δ Gb s x
  let G (z : ℝ × Space) := (-2 * inwardRadialCutoff (z.1 / K)) *
    ∑ j ∈ Finset.range (r + 1), ε u ^ (j + 2) * f j z
  have hH (j : ℕ) : ContDiffOn ℝ ∞ (Hc j) (Ici (a u) ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth
  have hf (j : ℕ) : ContDiffOn ℝ ∞ (f j) (Ici (a u) ×ˢ univ) := by
    apply ContDiffOn.sub
    · exact Complex.reCLM.contDiff.comp_contDiffOn
        (contDiffOn_inwardPacketHeatSourceAmbient lab.P lab.d Λ c ℓ Hc hH F (P u).centers
          (P u).taper_pos (P u).taper_lt (P u).chart_pos (P u).chart_lt (P u).chart_inside (j + 2))
    · exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_inwardSlowHeatSource c ℓ hH (j + 2))
  have hG : ContDiffOn ℝ ∞ G (Ici (a u) ×ˢ univ) :=
    (contDiffOn_const.mul (contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).contDiffOn).mul
      (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hf j))
  have hDf (s : ℝ) (hs : a u ≤ s) (z : UnitSphere) : G (s, z) = Df s z :=
    ((hist u).acousticModelGraphRhs_sphereSlow_sub_exterior_eq_heat_defect (P u) hr
      (hfirst u r hr) (ε u) K L δ Ω Gb t ⟨s, hs⟩ z).symm
  have he := hnorm (P u).radius_ge_one hG hDf κ.property y
    (mul_nonneg hC₀ (Real.rpow_nonneg (hε u).le _)) (fun l w hl ↦
      (hc l u r hr k κ y hlo hhi w (by omega) K L δ hK Ω Gb t).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ ↦ hC l)
          (Finset.mem_range_succ_iff.mpr (by omega))) (Real.rpow_nonneg (hε u).le _)))
    n le_rfl
  have hJ₀ := zero_lt_one.trans_le (P u).radius_ge_one
  let z : ℝ × Space := (κ, J u • (y : Space))
  let slab : Set (ℝ × Space) := Ici (a u) ×ˢ univ
  have hz : z ∈ slab := ⟨κ.property, mem_univ _⟩
  have hscale : (J u)⁻¹ • z.2 = (y : Space) := by
    change (J u)⁻¹ • (J u • (y : Space)) = _
    rw [smul_smul, inv_mul_cancel₀ hJ₀.ne', one_smul]
  have hn : ‖(J u)⁻¹ • z.2‖ = 1 := by rw [hscale, mem_sphere_zero_iff_norm.mp y.property]
  have hlin : Continuous (fun p : ℝ × Space ↦ (J u)⁻¹ • p.2) :=
    (continuous_const (y := (J u)⁻¹)).smul continuous_snd
  have hclose : ∀ᶠ p in 𝓝[slab] z, 3 / 4 < ‖(J u)⁻¹ • p.2‖ :=
    nhdsWithin_le_nhds (hlin.norm.continuousAt.eventually (Ioi_mem_nhds (by
      change 3 / 4 < ‖(J u)⁻¹ • z.2‖
      rw [hn]
      norm_num)))
  have hloc : (fun p : ℝ × Space ↦ Df p.1 (sphereNormalize ((J u)⁻¹ • p.2)))
      =ᶠ[𝓝[slab] z] slowNormal (J u) Df := by
    filter_upwards [hclose] with p hp
    exact (slowNormal_eq hp.le).symm
  change ‖iteratedFDerivWithin ℝ n (fun p : ℝ × Space ↦
    Df p.1 (sphereNormalize ((J u)⁻¹ • p.2))) slab z‖ ≤ _
  rw [hloc.iteratedFDerivWithin_eq (hloc.eq_of_nhdsWithin hz) n]
  exact he.trans_eq (mul_assoc _ _ _).symm


end InwardSequenceStage

/-- The first heat source has a zero spatial germ at radius one on the
packet exterior. The projected incident amplitude gives this inside an
active chart, and the angular taper gives it outside the chart. -/
theorem InwardPacketData.eventually_globalFirstHeatSource_one_eq_zero
    {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (hD : 1 ≤ D) (y : UnitSphere)
    (hy : ∀ k p, p ∈ P.packets k → (d / 10 + 1) / J ≤ dist y p) :
    (fun x : UnitSphere ↦ globalFirstHeatSource N Λ P.centers P.envelope
      P.radius_ge_one hD 1 x) =ᶠ[𝓝 y] (fun _ ↦ 0) := by
  have hs : ∀ᶠ x : UnitSphere in 𝓝 y, ∀ k,
      firstHeatSource N Λ (P.envelope k) (P.centers k) P.radius_ge_one hD 1 x = 0 := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : dist y (P.centers k) ≤ 4 * D / J
    · have hc : Continuous (fun x : UnitSphere ↦ frameProjection (P.centers k) (J • (x : Space))) :=
        (frameProjectionCLM (P.centers k)).continuous.comp ((continuous_const (y := J)).smul (continuous_subtypeVal : Continuous (Subtype.val : UnitSphere → Space)))
      have henv := P.eventually_envelope_eq_zero_and_correction_eq_const y hy k hk
      filter_upwards [hc.continuousAt.tendsto.eventually henv] with x hx
      have hamp : Differentiable ℝ (incidentAmplitude N Λ (P.envelope k)) :=
        by unfold incidentAmplitude
           exact ((contDiff_const.mul (P.envelope_smooth k)).div_const _).differentiable (by simp)
      unfold firstHeatSource chartTaperedSource projectedIncidentSource
      rw [slowIncidentSource_eq_sum (fun _ _ ↦ hamp)]
      simp [incidentAmplitude, hx.1]
    · have hd : Continuous (fun x : UnitSphere ↦ dist x (P.centers k)) :=
        continuous_id.dist continuous_const
      filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds (lt_of_not_ge hk))] with x hx
      exact firstHeatSource_eq_zero (P.centers k) P.radius_ge_one hD 1 hx.le
  filter_upwards [hs] with x hx
  exact Finset.sum_eq_zero fun k _ ↦ hx k

/-- The radius-one velocity of the first heat coefficient on the exterior
is half its scaled spherical Laplacian, with equality in every rotation word. -/
theorem InwardPacketData.scaledSphereWord_first_heat_velocity_one
    {N Λ : ℕ} {a aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (hD : 1 ≤ D) (ha : a ≤ 1) (H : InwardSmoothBackground a)
    (hheat : SolvesInwardSphericalHeat J
      (globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD) H)
    (y : UnitSphere) (hy : ∀ k p, p ∈ P.packets k → (d / 10 + 1) / J ≤ dist y p)
    (w : List (Fin 3 × Fin 3)) :
    scaledSphereWord J w (fun x ↦ 2 * derivWithin (fun t ↦ H.value (t, x)) (Ici a) 1) y =
      scaledSphereWord J w (fun x ↦ (J ^ 2)⁻¹ *
        sphereLaplacian (fun z ↦ H.value (1, z)) x / 2) y := by
  obtain ⟨s, hs, hso, hy'⟩ :=
    mem_nhds_iff.mp (P.eventually_globalFirstHeatSource_one_eq_zero hD y hy)
  apply scaledSphereWord_eqOn_of_isOpen J w hso _ hy'
  intro x hx
  have h := (hheat ⟨1, ha⟩ x).derivWithin (uniqueDiffOn_Ici a 1 ha)
  change derivWithin (fun t ↦ H.value (t, x)) (Ici a) 1 =
    globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD 1 x +
      (1 / (2 * J)) ^ 2 * sphereLaplacian (fun z ↦ H.value (1, z)) x at h
  change 2 * derivWithin (fun t ↦ H.value (t, x)) (Ici a) 1 = _
  have hz : globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD 1 x = 0 := hs hx
  rw [h, hz, zero_add]
  have hJ : J ≠ 0 := (zero_lt_one.trans_le P.radius_ge_one).ne'
  field_simp [hJ]


namespace InwardSequenceStage

/-- Every fixed scaled rotation word of the normalized tapered velocity
has the same exterior comparison as its value. -/
theorem exists_taperedSlow_velocity_exterior_word_le
    {ι : Type*} {a J D ε α : ι → ℝ} {aStar d ℓ : ℝ} {N Λ m : ℕ}
    {c : ℕ → ℝ} (hc : c 0 = 1) (hc₁ : c 1 = 2)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hℓ : 0 < ℓ) (hm : 3 ≤ m)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (T : ∀ u, InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (v : ι → ℝ → ℝ) (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t)
    (hD : ∀ u, 1 ≤ D u)
    (hheat : ∀ u, SolvesInwardSphericalHeat (J u)
      (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u))
      ((T u).slow () 0)) :
    let r := 2 * m - 2
    (∀ n b : ℕ, ∃ M ≥ (0 : ℝ), ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun k ↦ ((T u).slow () j).value (k, x)) (Ici (a u)) t) y| ≤
          M * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
            (1 + t / (ε u ^ (-1 / 128 : ℝ)) ^ 2) ^ b) →
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (A : ℝ),
      0 ≤ A →
      ( ∀ u (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
      |scaledSphereWord (J u) w (fun x ↦ (P u).correction x - (J u ^ 2)⁻¹ *
        sphereLaplacian (fun z ↦ ((T u).slow () 0).value (1, z)) x) y| ≤ A * ε u ^ (1 / 256 : ℝ)) →
      ∃ C ≥ (0 : ℝ), ∀ u, ε u < δ → ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
      (∀ k p, p ∈ (P u).packets k → (d / 10 + 1) / J u ≤ dist y p) →
      let B := 1 + ε u ^ 2
      let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
      let R := inwardGraphRadial (a u) (inwardTaperedGraph (radialCut (ε u)) Gb
        (fun z : ℝ × Space ↦ (T u).sphereSlow (P u) r (ε u) (z.1, z.2, 0)))
      |scaledSphereWord (J u) w (fun x ↦ (R (B, (x : Space)) - B⁻¹) / ε u ^ 2 -
        (2 * ℓ - aStar / ((Λ : ℝ) ^ 2 * N))) y| ≤
        C * ε u ^ (1 / 256 : ℝ) := by
  intro r hb
  have hr : 2 * m = r + 2 := by dsimp only [r]; omega
  obtain ⟨Cr, hCr, hrad⟩ := eventually_inwardRadialVelocityReplacement_le hc hrec hℓ 0 m
    (A := 3) (Nat.cast_le.mpr hm)
  obtain ⟨δ, hδ, hrad⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hrad
  refine ⟨δ, hδ, ?_⟩
  intro n A hA htrace
  obtain ⟨b, Ct, hCt, hcut⟩ := exists_inwardSlow_radial_taper_error_le r n 3
  obtain ⟨Mt, hMt, hbt⟩ := hb (2 * n + 1) b
  obtain ⟨M, hM, hb₀⟩ := hb (n + 2) 0
  choose Cj hCj hvel using fun j : Fin (r + 1) ↦
    exists_inwardRealSlowVelocity_mixedJet_bound c ℓ (j.val + 2) n (by omega) hM
  let C₀ := ∑ j, Cj j
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ ↦ hCj j
  refine ⟨A / 2 + 2 * M + (r + 1 : ℕ) * C₀ + Cr + Ct * Mt, by positivity, ?_⟩
  intro u hu w hw y hy B Gb R
  let e := ε u
  let H (j : ℕ) := ((T u).slow () j).value
  let V (j : ℕ) (x : Space) := inwardRealSlowVelocity (a u) c ℓ H (j + 2) B x
  let E := 2 * deriv Gb B - 2 * deriv (inwardRadialTaylorPotential c ℓ e m) B
  let F (z : ℝ × Space) := (inwardRadialCutoff (z.1 / radialCut e) - 1) *
    (T u).sphereSlow (P u) r e (z.1, z.2, 0)
  let W (x : Space) := inwardGraphRadial (a u) F (B, x)
  let γ := 2 * ℓ - aStar / ((Λ : ℝ) ^ 2 * N)
  have he : 0 < e := hε u
  have he₁ : e ≤ 1 := hε₁ u
  have ha₀ : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  have hB₁ : 1 ≤ B := le_add_of_nonneg_right (sq_nonneg e)
  have hB : a u ≤ B := (ha u).2.trans hB₁
  have hslab : B ∈ Icc (a u) (2 * radialCut e) := by
    have hK : 1 ≤ radialCut e := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he₁ (by norm_num)
    have he₂ := pow_le_one₀ he.le he₁ (n := 2)
    exact ⟨hB, by change 1 + e ^ 2 ≤ _; linarith only [hK, he₂]⟩
  have hGb : ContDiffOn ℝ ∞ Gb (Ioi (0 : ℝ)) :=
    contDiffOn_inwardRadialPotential (hα u) (mul_pos (sq_pos_of_pos he) hℓ) (hv u)
  have hp : 0 < B := zero_lt_one.trans_le hB₁
  let s := Finset.range (r + 1)
  have hsz : 0 ∈ s := Finset.mem_range.mpr (Nat.zero_lt_succ r)
  have heq (x : UnitSphere) : (R (B, (x : Space)) - B⁻¹) / e ^ 2 - γ =
      ((∑ j ∈ s.erase 0, e ^ j * V j x) + (V 0 x - γ)) + E / e ^ 2 + W x / e ^ 2 := by
    have hx := congrFun (inwardTaperedSlowArgument_eq_retained_add_errors (P u) (T u)
      hc ℓ e (radialCut e) hr hGb ha₀ hB) x
    change B * R (B, (x : Space)) - 1 =
      (∑ j ∈ s, e ^ (j + 2) * (B * V j x)) + B * (E + W x) at hx
    have hsum : (∑ j ∈ s, e ^ (j + 2) * (B * V j x)) =
        B * (e ^ 2 * ∑ j ∈ s, e ^ j * V j x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
    rw [hsum, ← Finset.sum_erase_add _ _ hsz, pow_zero, one_mul] at hx
    have hh : R (B, (x : Space)) - B⁻¹ =
        e ^ 2 * ((∑ j ∈ s.erase 0, e ^ j * V j x) + V 0 x) + (E + W x) := by
      apply mul_left_cancel₀ hp.ne'
      rw [mul_sub, mul_inv_cancel₀ hp.ne']
      linarith only [hx]
    rw [hh]
    field_simp [he.ne']
    ring
  let L (f : Space → ℝ) := scaledAngularWord (J u) w f y
  have hL (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) :
      L f = scaledSphereWord (J u) w (fun x ↦ f x) y :=
    (congrFun (scaledSphereWord_restrict (J u) w hf) y).symm
  have hadd {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (d : ℝ) :
      L (fun x ↦ f x + d * g x) = L f + d * L g :=
    congrFun (scaledAngularWord_add_const_mul (J u) d w hf hg) y
  have hmul {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (d : ℝ) :
      L (fun x ↦ d * f x) = d * L f :=
    congrFun (scaledAngularWord_const_mul (J u) d w hf) y
  have hf (j : ℕ) : ContDiff ℝ ∞ (V j) := by
    have hh := (contDiffOn_slow_velocity c ℓ ((T u).slow ()) (j + 2)).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨hB, mem_univ _⟩)
    change ContDiff ℝ ∞ (fun x ↦ B * V j x) at hh
    have h : V j = fun x ↦ B⁻¹ * (B * V j x) := funext fun x ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    rw [h]
    exact contDiff_const.mul hh
  have hF : ContDiffOn ℝ ∞ F (Ici (a u) ×ˢ univ) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const _)).sub contDiff_const).contDiffOn.mul
      (((T u).contDiffOn_sphereSlow (P u) r e).comp
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        (fun _ hz ↦ ⟨hz.1, mem_univ _⟩))
  have hWsm : ContDiff ℝ ∞ W :=
    (contDiffOn_slow_radial hF).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ ↦ ⟨hB, mem_univ _⟩)
  have hE : |L (fun _ ↦ E)| ≤ Cr * e ^ (3 : ℝ) := by
    refine (abs_scaled_angular_word_const_le (J u) E w y).trans ?_
    simpa only [iteratedDerivWithin_zero, E] using hrad (show e ∈ Ioo 0 δ from ⟨he, hu⟩)
      (α u) (hα u) (hα₁ u) (hround u) (v u) (hv u) (hode u) (hcmp u)
      (a u) (ha u).1 B hslab 0 le_rfl
  have hW : |L W| ≤ Ct * Mt * e ^ (3 : ℝ) := by
    rw [hL W hWsm]
    have hh := (hcut (P u) (T u) he he₁ hMt ha₀.le (hbt u) w 0 (by simpa only [zero_add] using hw) B hB y).2
    simpa only [iteratedDerivWithin_zero, W, F] using hh
  have hdiv {z K : ℝ} (hK : 0 ≤ K) (hz : |z| ≤ K * e ^ (3 : ℝ)) :
      |z / e ^ 2| ≤ K * e ^ (1 / 256 : ℝ) := by
    rw [abs_div, abs_of_nonneg (sq_nonneg e)]
    refine (div_le_div_of_nonneg_right hz (sq_nonneg e)).trans ?_
    have hpow : e ^ (3 : ℝ) = e ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast e 3
    rw [hpow, show K * e ^ 3 / e ^ 2 = K * e by field_simp [he.ne']]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_one e).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num))) hK
  have hterm (j : Fin (r + 1)) (hj : j.val ≠ 0) :
      |e ^ j.val * L (V j.val)| ≤ C₀ * e ^ (1 / 256 : ℝ) := by
    have hjr : j.val ≤ r := Nat.le_of_lt_succ j.isLt
    have h := hvel j he he₁ ha₀.le H (by simpa only [Nat.add_sub_cancel] using ((T u).slow () j).smooth)
      (fun l w hl t ht x ↦ by
        simpa only [Nat.add_sub_cancel, pow_zero, div_one] using hb₀ u j hjr l w (by omega) t ht x)
      0 w (by simpa only [zero_add] using hw) B hslab y
    have hV : |L (V j.val)| ≤ Cj j * e ^ (-((j.val + 2 : ℕ) : ℝ) / 4) := by
      change |scaledSphereWord (J u) w (fun x ↦ B * V j.val x) y| ≤ _ at h
      simp only [scaledSphereWord_const_mul, ← hL (V j.val) (hf j.val), abs_mul, abs_of_pos hp] at h
      exact (le_mul_of_one_le_left (abs_nonneg _) hB₁).trans h
    rw [abs_mul, abs_of_nonneg (pow_nonneg he.le _)]
    refine (mul_le_mul_of_nonneg_left hV (pow_nonneg he.le _)).trans ?_
    rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add he]
    apply mul_le_mul (Finset.single_le_sum (fun j _ ↦ hCj j) (Finset.mem_univ j))
      (Real.rpow_le_rpow_of_exponent_ge he he₁ _) (Real.rpow_nonneg he.le _) hC₀
    have hj₁ : (1 : ℝ) ≤ j.val := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hj)
    push_cast
    linarith only [hj₁]
  let Ψ (t : ℝ) (x : Space) := inwardGraphRadial (a u) (H 0) (t, x) / 2
  have hHsm := ((T u).slow () 0).smooth
  have hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ Ψ z.1 z.2) (Ici (a u) ×ˢ univ) :=
    (contDiffOn_slow_radial hHsm).div_const _
  have hΨeq (t : ℝ) (ht : a u ≤ t) (x : Space) :
      Ψ t x = derivWithin (fun s ↦ H 0 (s, x)) (Ici (a u)) t := by
    unfold Ψ
    rw [inwardGraphRadial_eq_derivWithin hHsm ht]
    ring
  have hΨs (t : ℝ) (ht : a u ≤ t) : ContDiff ℝ ∞ (Ψ t) :=
    hΨ.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨ht, mem_univ _⟩)
  let f (t : ℝ) := scaledSphereWord (J u) w (fun x ↦ Ψ t x) y
  let f₀ (t : ℝ) := scaledSphereWord (J u) w (fun x ↦ H 0 (t, x)) y
  have hft : ContDiffOn ℝ ∞ f (Ici (a u)) := contDiffOn_inward_scaledSphereWord hΨ w y
  have hft₀ : EqOn f (derivWithin f₀ (Ici (a u))) (Ici (a u)) := by
    intro t ht
    simpa only [f, f₀, hΨeq t ht, iteratedDerivWithin_one] using
      scaledSphereWord_iteratedDerivWithin_comm (J := J u) hHsm
        (fun _ _ _ ↦ rfl) 1 w ht y
  have hdiff := Convex.norm_image_sub_le_of_norm_derivWithin_le
    (f := f) (hft.differentiableOn (by simp)) (C := M * (e ^ (-1 / 128 : ℝ)) ^ 2)
    (fun t ht ↦ by
      rw [derivWithin_congr hft₀ (hft₀ ht), ← iteratedDerivWithin_one (f := derivWithin f₀ (Ici (a u))),
        ← iteratedDerivWithin_succ']
      have hh := scaledSphereWord_iteratedDerivWithin_comm (J := J u) hHsm
        (fun _ _ _ ↦ rfl) 2 w ht y
      change ‖iteratedDerivWithin 2 f₀ (Ici (a u)) t‖ ≤ _
      rw [← hh, Real.norm_eq_abs]
      simpa only [pow_zero, div_one, Nat.mul_zero, Nat.zero_add] using
        hb₀ u 0 (Nat.zero_le _) 2 w (by omega) t ht y)
    (convex_Ici (a u)) (ha u).2 hB
  have hmove : |f B - f 1| ≤ M * e ^ (1 / 256 : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show B - 1 = e ^ 2 by dsimp only [B, e]; ring,
      abs_of_nonneg (sq_nonneg e)] at hdiff
    refine hdiff.trans ?_
    rw [mul_assoc, ← Real.rpow_mul_natCast he.le, ← Real.rpow_two, ← Real.rpow_add he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)) hM
  let G₀ (x : Space) := 2 * ℓ + 2 * Ψ 1 x - γ
  have hG₀ : ContDiff ℝ ∞ G₀ := (contDiff_const.add (contDiff_const.mul (hΨs 1 (ha u).2))).sub contDiff_const
  have hlead : |L G₀| ≤ A / 2 * e ^ (1 / 256 : ℝ) := by
    rw [hL G₀ hG₀]
    have hnear := ((P u).eventually_tapered_envelope_eq_zero_and_correction_eq_const y hy).and
      ((P u).eventually_globalFirstHeatSource_one_eq_zero (hD u) y hy)
    obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.mp hnear
    let lap (x : UnitSphere) := (J u ^ 2)⁻¹ *
      sphereLaplacian (fun z ↦ H 0 (1, z)) x
    have hh : EqOn (fun x : UnitSphere ↦ G₀ x) (fun x ↦ -(1 / 2 : ℝ) *
        ((P u).correction x - lap x)) U := by
      intro x hx
      have hJ : J u ≠ 0 := (zero_lt_one.trans_le (P u).radius_ge_one).ne'
      have hs := (hheat u ⟨1, (ha u).2⟩ x).derivWithin (uniqueDiffOn_Ici (a u) 1 (ha u).2)
      have hsrc : globalFirstHeatSource N Λ (P u).centers (P u).envelope
          (P u).radius_ge_one (hD u) 1 x = 0 := (hU hx).2
      change derivWithin (fun t ↦ H 0 (t, x)) (Ici (a u)) 1 =
        globalFirstHeatSource N Λ (P u).centers (P u).envelope
          (P u).radius_ge_one (hD u) 1 x +
            (1 / (2 * J u)) ^ 2 * sphereLaplacian (fun z ↦ H 0 (1, z)) x at hs
      rw [hsrc, zero_add] at hs
      have hcorr : (P u).correction x = -2 * (aStar / ((Λ : ℝ) ^ 2 * N)) := (hU hx).1.2
      change G₀ x = _
      dsimp only [G₀, γ, lap]
      rw [hcorr, hΨeq 1 (ha u).2, hs]
      field_simp [hJ]
      ring
    rw [scaledSphereWord_eqOn_of_isOpen (J u) w hUo hh hyU,
      scaledSphereWord_const_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left (htrace u w hw y) (by norm_num)).trans_eq (by ring)
  have hV0 : V 0 = fun x ↦ 2 * ℓ + 2 * Ψ B x := by
    funext x
    unfold V inwardRealSlowVelocity
    rw [show 0 + 2 = 2 * 1 by decide, radialProfileVelocity_even c ℓ B (n := 1) (by decide)]
    simp only [hc₁, pow_one, pow_zero, mul_one, show 2 ≤ 2 * 1 by decide,
      ite_true, show 2 * 1 - 2 = 0 by decide, hΨeq B hB]
  have hzero : |L (fun x ↦ V 0 x - γ)| ≤ (A / 2 + 2 * M) * e ^ (1 / 256 : ℝ) := by
    rw [hV0, show (fun x ↦ 2 * ℓ + 2 * Ψ B x - γ) =
        (fun x ↦ (G₀ x + 2 * Ψ B x) + (-2 : ℝ) * Ψ 1 x) from
          funext fun x ↦ by dsimp only [G₀]; ring,
      hadd (hG₀.add (contDiff_const.mul (hΨs B hB))) (hΨs 1 (ha u).2),
      hadd hG₀ (hΨs B hB), hL _ (hΨs B hB), hL _ (hΨs 1 (ha u).2)]
    change |L G₀ + 2 * f B + -2 * f 1| ≤ _
    rw [show L G₀ + 2 * f B + -2 * f 1 = L G₀ + 2 * (f B - f 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), add_mul, mul_assoc]
    exact add_le_add hlead (mul_le_mul_of_nonneg_left hmove (by norm_num))
  have hrest : |∑ j ∈ s.erase 0, e ^ j * L (V j)| ≤
      (r + 1 : ℕ) * C₀ * e ^ (1 / 256 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ s.erase 0, C₀ * e ^ (1 / 256 : ℝ) := Finset.sum_le_sum fun j hj ↦
        hterm ⟨j, Finset.mem_range.mp (Finset.mem_of_mem_erase hj)⟩ (Finset.ne_of_mem_erase hj)
      _ = ((s.erase 0).card : ℝ) * (C₀ * e ^ (1 / 256 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (show (s.erase 0).card ≤ r + 1 from
            (Finset.card_erase_le (s := s) (a := 0)).trans
              (le_of_eq (Finset.card_range (n := r + 1))))) (by positivity)
  let G (j : ℕ) (x : Space) := e ^ j * V j x
  have hG j : ContDiff ℝ ∞ (G j) := contDiff_const.mul (hf j)
  let mid (x : Space) := (∑ j ∈ s.erase 0, G j x) + (V 0 x - γ)
  have hsumsm : ContDiff ℝ ∞ (fun x ↦ ∑ j ∈ s.erase 0, G j x) :=
    ContDiff.sum fun j _ ↦ hG j
  have hmid : ContDiff ℝ ∞ mid := hsumsm.add ((hf 0).sub contDiff_const)
  let g (x : Space) := mid x + (e ^ 2)⁻¹ * E + (e ^ 2)⁻¹ * W x
  have hg : ContDiff ℝ ∞ g := (hmid.add contDiff_const).add (contDiff_const.mul hWsm)
  have he_g : (fun x : UnitSphere ↦ (R (B, (x : Space)) - B⁻¹) / e ^ 2 - γ) =
      fun x : UnitSphere ↦ g x := by
    funext x
    rw [heq]
    dsimp only [g, G, mid]
    ring
  change |scaledSphereWord (J u) w (fun x ↦ (R (B, (x : Space)) - B⁻¹) / e ^ 2 - γ) y| ≤ _
  rw [he_g, ← hL g hg]
  have hmidword : L mid =
      (∑ j ∈ s.erase 0, e ^ j * L (V j)) + L (fun x ↦ V 0 x - γ) := by
    have he : mid = fun x ↦ (∑ j ∈ s.erase 0, G j x) + 1 * (V 0 x - γ) := by
      funext x
      simp only [mid, one_mul]
    rw [he, hadd hsumsm ((hf 0).sub contDiff_const) 1, one_mul]
    congr 1
    unfold L
    rw [scaledAngularWord_finset_sum _ _ _ (fun j _ ↦ hG j)]
    exact Finset.sum_congr rfl fun j _ ↦ hmul (hf j) _
  have hgword : L g = (∑ j ∈ s.erase 0, e ^ j * L (V j)) + L (fun x ↦ V 0 x - γ) +
      (L (fun _ ↦ E) / e ^ 2) + L W / e ^ 2 := by
    dsimp only [g]
    rw [hadd (hmid.add contDiff_const) hWsm, hadd hmid (contDiff_const (c := E)), hmidword]
    ring
  rw [hgword]
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hrest hzero))
      (hdiv hCr hE))) (hdiv (mul_nonneg hCt hMt) hW))).trans_eq (by ring)


/-- The normalized radial velocity of the tapered slow packet at quadratic
height has the exterior coefficient `2 * ℓ - AStar`. The differentiated
taper error is estimated by radial decay on its entire support. -/
theorem exists_taperedSlow_velocity_exterior_value_le
    {ι : Type*} {a J D ε α : ι → ℝ} {aStar d ℓ : ℝ} {N Λ m : ℕ}
    {c : ℕ → ℝ} (hc : c 0 = 1) (hc₁ : c 1 = 2)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hℓ : 0 < ℓ) (hm : 3 ≤ m)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (T : ∀ u, InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (v : ι → ℝ → ℝ) (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t)
    (hD : ∀ u, 1 ≤ D u)
    (hheat : ∀ u, SolvesInwardSphericalHeat (J u)
      (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u))
      ((T u).slow () 0))
    {A : ℝ} (hA : 0 ≤ A)
    (htrace : ∀ u (y : UnitSphere),
      |(P u).correction y - (J u ^ 2)⁻¹ * sphereLaplacian
        (fun x ↦ ((T u).slow () 0).value (1, x)) y| ≤ A * ε u ^ (1 / 256 : ℝ)) :
    let r := 2 * m - 2
    (∀ n b : ℕ, ∃ M ≥ (0 : ℝ), ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun k ↦ ((T u).slow () j).value (k, x)) (Ici (a u)) t) y| ≤
          M * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
            (1 + t / (ε u ^ (-1 / 128 : ℝ)) ^ 2) ^ b) →
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, ε u < δ → ∀ y : UnitSphere,
      (∀ k p, p ∈ (P u).packets k → (d / 10 + 1) / J u ≤ dist y p) →
      let B := 1 + ε u ^ 2
      let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
      let R := inwardGraphRadial (a u) (inwardTaperedGraph (radialCut (ε u)) Gb
        (fun z : ℝ × Space ↦ (T u).sphereSlow (P u) r (ε u) (z.1, z.2, 0)))
      |(R (B, (y : Space)) - B⁻¹) / ε u ^ 2 - (2 * ℓ - aStar / ((Λ : ℝ) ^ 2 * N))| ≤
        C * ε u ^ (1 / 256 : ℝ) := by
  intro r hb
  obtain ⟨δ, hδ, h⟩ :=
    exists_taperedSlow_velocity_exterior_word_le hc hc₁ hrec hℓ hm P T v ha hε hε₁
      hα hα₁ hround hv hode hcmp hD hheat hb
  obtain ⟨C, hC, h⟩ := h 0 A hA (fun u w hw y ↦ by
    have hw' : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact htrace u y)
  refine ⟨C, hC, δ, hδ, fun u hu y hy ↦ ?_⟩
  simpa only [scaledSphereWord] using h u hu [] (by simp) y hy

/-- Taking the reciprocal of the tapered exterior velocity preserves its
leading coefficient with the opposite sign at quadratic height. -/
theorem exists_taperedSlow_reciprocal_exterior_value_le
    {ι : Type*} {a J D ε α : ι → ℝ} {aStar d ℓ : ℝ} {N Λ m : ℕ}
    {c : ℕ → ℝ} (hc : c 0 = 1) (hc₁ : c 1 = 2)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hℓ : 0 < ℓ) (hm : 3 ≤ m)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (T : ∀ u, InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (v : ι → ℝ → ℝ) (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t)
    (hD : ∀ u, 1 ≤ D u)
    (hheat : ∀ u, SolvesInwardSphericalHeat (J u)
      (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u))
      ((T u).slow () 0))
    {A : ℝ} (hA : 0 ≤ A)
    (htrace : ∀ u (y : UnitSphere),
      |(P u).correction y - (J u ^ 2)⁻¹ * sphereLaplacian
        (fun x ↦ ((T u).slow () 0).value (1, x)) y| ≤ A * ε u ^ (1 / 256 : ℝ)) :
    let r := 2 * m - 2
    (∀ n b : ℕ, ∃ M ≥ (0 : ℝ), ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun k ↦ ((T u).slow () j).value (k, x)) (Ici (a u)) t) y| ≤
          M * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
            (1 + t / (ε u ^ (-1 / 128 : ℝ)) ^ 2) ^ b) →
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, ε u < δ → ∀ y : UnitSphere,
      (∀ k p, p ∈ (P u).packets k → (d / 10 + 1) / J u ≤ dist y p) →
      let B := 1 + ε u ^ 2
      let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
      let R := inwardGraphRadial (a u) (inwardTaperedGraph (radialCut (ε u)) Gb
        (fun z : ℝ × Space ↦ (T u).sphereSlow (P u) r (ε u) (z.1, z.2, 0)))
      1 / 4 ≤ R (B, (y : Space)) ∧
      |-(B - 1 / R (B, (y : Space))) / ε u ^ 2 - (aStar / ((Λ : ℝ) ^ 2 * N) - 2 * ℓ)| ≤
        C * ε u ^ (1 / 256 : ℝ) := by
  intro r hb
  obtain ⟨C, hC, δ, hδ, hvel⟩ :=
    exists_taperedSlow_velocity_exterior_value_le hc hc₁ hrec hℓ hm P T v ha hε hε₁
      hα hα₁ hround hv hode hcmp hD hheat hA htrace hb
  let γ := 2 * ℓ - aStar / ((Λ : ℝ) ^ 2 * N)
  let M := |γ| + C
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) hC
  obtain ⟨η, hη, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (small_at_zero_rpow M (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 8))
  refine ⟨C + 4 * M * (M + 3), by positivity, min δ η, lt_min hδ hη, ?_⟩
  intro u hu y hy B Gb R
  let e := ε u
  let U := R (B, (y : Space))
  let V := (U - B⁻¹) / e ^ 2
  have he : 0 < e := hε u
  have he₁ : e ≤ 1 := hε₁ u
  have he₂ : e ^ 2 ≤ 1 := pow_le_one₀ he.le he₁
  have hB₁ : 1 ≤ B := le_add_of_nonneg_right (sq_nonneg e)
  have hB₂ : B ≤ 2 := by change 1 + e ^ 2 ≤ 2; linarith only [he₂]
  have hp : 0 < B := zero_lt_one.trans_le hB₁
  have hV : |V - γ| ≤ C * e ^ (1 / 256 : ℝ) := hvel u (lt_of_lt_of_le hu (min_le_left _ _)) y hy
  have hVm : |V| ≤ M := by
    have hc : |V - γ| ≤ C := hV.trans (mul_le_of_le_one_right hC
      (Real.rpow_le_one he.le he₁ (by norm_num)))
    calc
      |V| = |(V - γ) + γ| := congrArg abs (by ring)
      _ ≤ |V - γ| + |γ| := abs_add_le _ _
      _ ≤ C + |γ| := add_le_add hc le_rfl
      _ = M := add_comm _ _
  have hUV : U = B⁻¹ + e ^ 2 * V := by
    dsimp only [V]
    field_simp [he.ne']
    ring
  have hsmall' : M * e ^ (2 : ℝ) ≤ 1 / 8 :=
    hsmall ⟨he, lt_of_lt_of_le hu (min_le_right _ _)⟩
  rw [Real.rpow_two] at hsmall'
  have hlow : 1 / 4 ≤ U := by
    have hInv : (2 : ℝ)⁻¹ ≤ B⁻¹ := (inv_le_inv₀ (by norm_num) hp).2 hB₂
    have hpert := mul_le_mul_of_nonneg_left (neg_abs_le V) (sq_nonneg e)
    have hm := mul_le_mul_of_nonneg_left hVm (sq_nonneg e)
    rw [hUV]
    linarith only [hInv, hpert, hm, hsmall']
  have hu₀ : 0 < U := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hlow
  have hdiff : |U - B| ≤ (M + 3) * e ^ 2 := by
    have h : U - B = e ^ 2 * (V - (B + 1) / B) := by
      rw [hUV]
      field_simp [hp.ne']
      have hB : B - 1 = e ^ 2 := by dsimp only [B, e]; ring
      nlinarith only [hB, congrArg (fun z : ℝ ↦ z * (B + 1)) hB]
    have hb : 0 ≤ (B + 1) / B := by positivity
    have hb' : (B + 1) / B ≤ 3 := by
      apply (div_le_iff₀ hp).2
      linarith only [hB₁]
    rw [h, abs_mul, abs_of_nonneg (sq_nonneg e), mul_comm (M + 3)]
    have htriangle : |V - (B + 1) / B| ≤ |V| + |(B + 1) / B| := by
      simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le V (-((B + 1) / B)))
    exact mul_le_mul_of_nonneg_left (htriangle.trans
      (add_le_add hVm (by rwa [abs_of_nonneg hb]))) (sq_nonneg e)
  have hrecip : -(B - 1 / U) / e ^ 2 + V = V * (U - B) / U := by
    have hh : B * U - 1 = B * e ^ 2 * V := by rw [hUV, mul_add, mul_inv_cancel₀ hp.ne']; ring
    field_simp [he.ne', hu₀.ne']
    nlinarith only [hh]
  have herr : |V * (U - B) / U| ≤ 4 * M * (M + 3) * e ^ (1 / 256 : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos hu₀, div_eq_mul_inv]
    have hi : U⁻¹ ≤ 4 := by
      calc
        U⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := (inv_le_inv₀ hu₀ (by norm_num : (0 : ℝ) < 1 / 4)).2 hlow
        _ = 4 := by norm_num
    refine (mul_le_mul (mul_le_mul hVm hdiff (abs_nonneg _) hM) hi
      (inv_nonneg.mpr hu₀.le) (by positivity)).trans ?_
    have hh : e ^ 2 ≤ e ^ (1 / 256 : ℝ) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
    calc
      _ = (4 * M * (M + 3)) * e ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  rw [show aStar / ((Λ : ℝ) ^ 2 * N) - 2 * ℓ = -γ by dsimp only [γ]; ring, sub_neg_eq_add]
  change 1 / 4 ≤ U ∧ |-(B - 1 / U) / e ^ 2 + γ| ≤ _
  refine ⟨hlow, ?_⟩
  rw [show -(B - 1 / U) / e ^ 2 + γ =
      (-(B - 1 / U) / e ^ 2 + V) - (V - γ) by ring, hrecip]
  have hh := abs_add_le (V * (U - B) / U) (-(V - γ))
  rw [← sub_eq_add_neg, abs_neg] at hh
  exact (hh.trans (add_le_add herr hV)).trans_eq (by ring)


private theorem norm_real_const_jet_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (x : E) (c : ℝ) : ‖iteratedFDeriv ℝ n (fun _ : E ↦ c) x‖ ≤ |c| := by
  cases n with
  | zero => simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, le_refl]
  | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _), Pi.zero_apply, norm_zero]; exact abs_nonneg _

/-- At a quadratic radius, a uniform velocity expansion in slow jets
passes through reciprocal evaluation with the same error exponent. -/
theorem exists_normalized_reciprocal_error_jet_bound
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ι → ℝ} (he : ∀ u, 0 < ε u) (he₁ : ∀ u, ε u ≤ 1)
    (X : ι → Set E) (S : ι → E → ℝ) (hS : ∀ u, ContDiff ℝ ∞ (S u))
    (hS₀ : ∀ u x, S u x ≠ 0) (hSm : ∀ u x, x ∈ X u → 1 / 4 ≤ S u x) (γ : ℝ) :
    let B (u : ι) := 1 + ε u ^ 2
    let D (u : ι) (x : E) := (S u x - (B u)⁻¹) / ε u ^ 2 - γ
    (∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ u x, x ∈ X u →
      ‖iteratedFDeriv ℝ n (D u) x‖ ≤ C * ε u ^ (1 / 256 : ℝ)) →
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ u x, x ∈ X u →
      ‖iteratedFDeriv ℝ n (fun y ↦ -(B u - 1 / S u y) / ε u ^ 2 + γ) x‖ ≤
        C * ε u ^ (1 / 256 : ℝ) := by
  intro B D hD
  choose C hC hDj using hD
  have hB (u : ι) : 1 ≤ B u := le_add_of_nonneg_right (sq_nonneg (ε u))
  have hB₂ (u : ι) : B u ≤ 2 := by
    change 1 + ε u ^ 2 ≤ 2
    have hh := pow_le_one₀ (he u).le (he₁ u) (n := 2)
    linarith only [hh]
  have hBp (u : ι) := zero_lt_one.trans_le (hB u)
  have hDs (u : ι) : ContDiff ℝ ∞ (D u) :=
    (((hS u).sub contDiff_const).div_const _).sub contDiff_const
  have heq (u : ι) : S u =
      fun x ↦ ε u ^ 2 * D u x + ((B u)⁻¹ + ε u ^ 2 * γ) := by
    funext x
    dsimp only [D]
    field_simp [(he u).ne']
    ring
  have hconst (u : ι) : |(B u)⁻¹ + ε u ^ 2 * γ| ≤ 1 + |γ| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (inv_pos.mpr (hBp u)), abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (inv_le_one_of_one_le₀ (hB u))
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (he u).le (he₁ u)))
  have hSj (n : ℕ) : ∃ C' : ℝ, ∃ b : ℕ, 0 ≤ C' ∧
      ∀ u x, x ∈ X u → ‖iteratedFDeriv ℝ n (S u) x‖ ≤ C' * (1 : ℝ)⁻¹ ^ b := by
    refine ⟨C n + (1 + |γ|), 0, by positivity [hC n], ?_⟩
    intro u x hx
    rw [pow_zero, mul_one, heq u,
      fun_iteratedFDeriv_add_apply ((contDiff_const.mul (hDs u)).contDiffAt.of_le (by simp)) contDiffAt_const]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_real_const_jet_le _ _ _).trans (hconst u)))
    change ‖iteratedFDeriv ℝ n (fun y ↦ (ε u ^ 2) • D u y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hDs u).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (he u).le (he₁ u))).trans
      ((hDj n u x hx).trans (mul_le_of_le_one_right (hC n)
        (Real.rpow_le_one (he u).le (he₁ u) (by norm_num))))
  choose K b hK hI using exists_polynomial_jets_inv_family
    (ε := fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
    hS (fun u x _ ↦ hS₀ u x) hSj 4 0 (fun u x hx ↦ by
      have hp : 0 < S u x := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (hSm u x hx)
      rw [pow_zero, mul_one, abs_of_pos (inv_pos.mpr hp)]
      calc
        (S u x)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := (inv_le_inv₀ hp (by norm_num)).2 (hSm u x hx)
        _ = 4 := by norm_num)
  intro n
  let K₀ := ∑ j ∈ Finset.range (n + 1), K j
  let C₀ := ∑ j ∈ Finset.range (n + 1), C j
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun j _ ↦ hK j
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ ↦ hC j
  let A := (2 + |γ|) * C₀ + |γ| * (3 + |γ|)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨(2 : ℝ) ^ n * (A * K₀), by positivity, ?_⟩
  intro u x hx
  let e := ε u
  let c := γ * ((B u)⁻¹ - B u + γ * e ^ 2)
  let F (y : E) := (-(B u - γ * e ^ 2)) * D u y + c
  have hF : ContDiff ℝ ∞ F := (contDiff_const.mul (hDs u)).add contDiff_const
  have hI' : ContDiff ℝ ∞ (fun y ↦ (S u y)⁻¹) := (hS u).inv (hS₀ u)
  have hf (y : E) : -(B u - 1 / S u y) / e ^ 2 + γ = F y * (S u y)⁻¹ := by
    have h := congrFun (heq u) y
    have hz : (S u y - (B u)⁻¹) = e ^ 2 * (D u y + γ) := by
      rw [h]
      ring
    have hh : B u * S u y - 1 = B u * (e ^ 2 * (D u y + γ)) := by
      rw [← hz, mul_sub, mul_inv_cancel₀ (hBp u).ne']
    have hv : -(B u - 1 / S u y) / e ^ 2 = -(B u * (D u y + γ)) / S u y := by
      rw [show -(B u - 1 / S u y) = -(B u * S u y - 1) / S u y by field_simp [hS₀ u y],
        hh, div_div]
      rw [show -(B u * (e ^ 2 * (D u y + γ))) = -(B u * (D u y + γ)) * e ^ 2 by ring]
      exact mul_div_mul_right _ _ (pow_ne_zero _ (he u).ne')
    rw [hv]
    calc
      _ = (-(B u * (D u y + γ)) + γ * S u y) / S u y := by
        field_simp [hS₀ u y]
      _ = _ := by
        dsimp only [F, c]
        rw [congrFun (heq u) y]
        ring
  have hb : |-(B u - γ * e ^ 2)| ≤ 2 + |γ| := by
    rw [abs_neg, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (hBp u), abs_neg, abs_mul, abs_of_nonneg (sq_nonneg e)]
    exact add_le_add (hB₂ u) (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (he u).le (he₁ u)))
  let τ := e ^ (1 / 256 : ℝ)
  have ht : 0 ≤ τ := Real.rpow_nonneg (he u).le _
  have heτ : e ^ 2 ≤ τ := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (he u) (he₁ u) (by norm_num)
  have hc : |c| ≤ |γ| * (3 + |γ|) * τ := by
    have h : (B u)⁻¹ - B u = -(e ^ 2 * ((B u + 1) / B u)) := by
      field_simp [(hBp u).ne']
      have hb : B u - 1 = e ^ 2 := by dsimp only [B, e]; ring
      nlinarith only [hb, congrArg (fun z : ℝ ↦ z * (B u + 1)) hb]
    have hh : |(B u + 1) / B u| ≤ 3 := by
      rw [abs_of_pos (div_pos (by linarith only [hB u]) (hBp u))]
      exact (div_le_iff₀ (hBp u)).2 (by linarith only [hB u])
    rw [show c = γ * ((B u)⁻¹ - B u + γ * e ^ 2) from rfl, abs_mul, h]
    calc
      _ ≤ |γ| * (e ^ 2 * 3 + |γ| * e ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg e), abs_mul, abs_of_nonneg (sq_nonneg e)]
        exact add_le_add (mul_le_mul_of_nonneg_left hh (sq_nonneg e)) le_rfl
      _ = |γ| * (3 + |γ|) * e ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left heτ (by positivity)
  have hFj (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j F x‖ ≤ A * τ := by
    unfold F
    rw [fun_iteratedFDeriv_add_apply ((contDiff_const.mul (hDs u)).contDiffAt.of_le (by simp)) contDiffAt_const]
    have hprod : ‖iteratedFDeriv ℝ j (fun y ↦ (-(B u - γ * e ^ 2)) * D u y) x‖ ≤
        (2 + |γ|) * (C₀ * τ) := by
      change ‖iteratedFDeriv ℝ j (fun y ↦ (-(B u - γ * e ^ 2)) • D u y) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' ((hDs u).contDiffAt.of_le (by simp)),
        norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hb ((hDj j u x hx).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_range_succ_iff.mpr hj)) ht))
        (norm_nonneg _) (by positivity)
    exact ((norm_add_le _ _).trans (add_le_add hprod
      ((norm_real_const_jet_le j x c).trans hc))).trans_eq (by dsimp only [A]; ring)
  have hIj (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (fun y ↦ (S u y)⁻¹) x‖ ≤ K₀ := by
    have hh := hI j u x hx
    rw [inv_one, one_pow, mul_one] at hh
    exact hh.trans (Finset.single_le_sum (fun j _ ↦ hK j) (Finset.mem_range_succ_iff.mpr hj))
  rw [show (fun y ↦ -(B u - 1 / S u y) / e ^ 2 + γ) = _ from funext hf,
    ← iteratedFDerivWithin_univ]
  refine (norm_slow_jet_mul uniqueDiffOn_univ (mem_univ x) hF.contDiffOn hI'.contDiffOn
    (mul_nonneg hA ht) hK₀ (fun j hj ↦ by rw [iteratedFDerivWithin_univ]; exact hFj j hj)
    (fun j hj ↦ by rw [iteratedFDerivWithin_univ]; exact hIj j hj) le_rfl).trans_eq ?_
  ring

/-- The actual cubic mean on the packet exterior has the prescribed
coefficient in every slow chart jet. The small-parameter interval is
common to all finite derivative orders. -/
theorem exists_inward_actual_exterior_gamma_jets_le
    {ι : Type*} {a J D ε α : ι → ℝ} {aStar d ℓ : ℝ} {N Λ m : ℕ}
    {c : ℕ → ℝ} (hc : c 0 = 1) (hc₁ : c 1 = 2)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hℓ : 0 < ℓ) (hm : 3 ≤ m)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (T : ∀ u, InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (v : ι → ℝ → ℝ) (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t)
    (hD : ∀ u, 1 ≤ D u)
    (hheat : ∀ u, SolvesInwardSphericalHeat (J u)
      (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u))
      ((T u).slow () 0))
    (htrace : ∀ n : ℕ, ∃ A ≥ (0 : ℝ), ∀ u (w : List (Fin 3 × Fin 3)), w.length ≤ n →
      ∀ y : UnitSphere, |scaledSphereWord (J u) w (fun x ↦ (P u).correction x -
        (J u ^ 2)⁻¹ * sphereLaplacian (fun z ↦ ((T u).slow () 0).value (1, z)) x) y| ≤
        A * ε u ^ (1 / 256 : ℝ))
    (hDJ : ∀ u, 12 * D u ≤ J u)
    (k : ∀ u, Fin (P u).count)
    (R : ι → ℝ × InwardTraceParameters → ℝ) (S : ι → ℝ × (ℝ × ℝ) → ℝ)
    (hR : ∀ u, ContDiff ℝ ∞ (R u)) (hS : ∀ u, ContDiff ℝ ∞ (S u))
    (hγ : 0 < aStar / ((Λ : ℝ) ^ 2 * N) - 2 * ℓ) :
    let r := 2 * m - 2
    (∀ n b : ℕ, ∃ M ≥ (0 : ℝ), ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun k ↦ ((T u).slow () j).value (k, x)) (Ici (a u)) t) y| ≤
          M * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
            (1 + t / (ε u ^ (-1 / 128 : ℝ)) ^ 2) ^ b) →
    let B (u : ι) := 1 + ε u ^ 2 * 1
    let Q (u : ι) (z : InwardTraceParameters) :=
      angularPotential N (incidentAmplitude N Λ ((P u).envelope (k u)) z.1) z.2
    let X (u : ι) : Set (ℝ × ℝ) := {x | ∃ y : UnitSphere,
      (∀ j p, p ∈ (P u).packets j → (d / 10 + 1) / J u ≤ dist y p) ∧
      dist y ((P u).centers (k u)) ≤ 4 * D u / J u ∧
      x = frameProjection ((P u).centers (k u)) (J u • (y : Space))}
    let R' (u : ι) (z : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) := R u (z.1, z.2.2, z.2.1)
    let Q' (u : ι) (z : (ℝ × ℝ) × (ℝ × ℝ)) := Q u (z.2, z.1)
    let H (u : ι) (z : (ℝ × ℝ) × (ℝ × ℝ)) := ε u ^ 3 * inwardInitialCorrector (ε u) 1 N Λ (R' u) (Q' u) z
    let U (u : ι) := inwardQuadraticNormalizedTilt (ε u) 1 (10 * N) Λ (R u) (Q u)
    let Rslow (u : ι) := inwardGraphRadial (a u)
      (inwardTaperedGraph (radialCut (ε u)) (inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u))
        (fun z : ℝ × Space ↦ (T u).sphereSlow (P u) r (ε u) (z.1, z.2, 0)))
    (∀ u x, x ∈ X u → ‖x‖ ≤ (ε u)⁻¹) →
    (∀ u x, S u (B u, x) ≠ 0) →
    (∀ u x, x ∈ frameChartDisk (5 * D u) →
      S u (B u, x) = Rslow u (B u, sphereNormalize (frameChart ((P u).centers (k u)) (J u) x))) →
    (∀ u, ContDiff ℝ ∞ (U u)) →
    (∀ u y t, Function.Periodic (fun s ↦ U u (y, s, t)) (2 * Real.pi)) →
    (∀ u y s, Function.Periodic (fun t ↦ U u (y, s, t)) (2 * Real.pi)) →
    (∀ u, ContDiff ℝ ∞ (H u)) →
    (∀ u z, R' u (inwardInitialHeight (ε u) 1 N Λ (R' u) (Q' u) z, z) ≠ 0) →
    (∀ u, ∀ x ∈ X u, ∀ θ, 1 / 4 ≤ R u (B u, x, θ)) →
    (∀ n : ℕ, ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧ ∀ u, ∀ x ∈ X u, ∀ θ,
      ‖iteratedFDeriv ℝ n (fun z : InwardTraceParameters ↦ R u (B u, z)) (x, θ)‖ ≤ C * (ε u)⁻¹ ^ b ∧
      ‖iteratedFDeriv ℝ n (fun z : InwardTraceParameters ↦ S u (B u, z.1)) (x, θ)‖ ≤ C * (ε u)⁻¹ ^ b) →
    (∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ u, ∀ x ∈ X u, ∀ θ,
      ‖iteratedFDeriv ℝ n (fun z : InwardTraceParameters ↦ R u (B u, z) - S u (B u, z.1)) (x, θ)‖ ≤
        C * ε u ^ q) →
    (∀ n : ℕ, ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧ ∀ u, ∀ x ∈ X u, ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (R' u) (B u + t * H u (θ, x), (θ, x))‖ ≤ C * (ε u)⁻¹ ^ b) →
    ∃ δ > (0 : ℝ),
      (∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ u, ε u < δ → ∀ x ∈ X u,
        ‖iteratedFDeriv ℝ n (fun z ↦ inwardInitialGamma (J u) (ε u) 1 N Λ (R' u) (Q' u) z -
          (aStar / ((Λ : ℝ) ^ 2 * N) - 2 * ℓ)) x‖ ≤ C * ε u ^ (1 / 256 : ℝ)) ∧
      ∀ u, ε u < δ → ∀ x ∈ X u,
        (aStar / ((Λ : ℝ) ^ 2 * N) - 2 * ℓ) / 2 ≤ inwardInitialGamma (J u) (ε u) 1 N Λ (R' u) (Q' u) x := by
  intro r hb B Q X R' Q' H U Rslow hsize hS₀ hSphys hU hp₁ hp₂ hH hheight hV₀ hj hfast hseg
  obtain ⟨δw, hδw, hword⟩ :=
    exists_taperedSlow_velocity_exterior_word_le hc hc₁ hrec hℓ hm P T v ha hε hε₁
      hα hα₁ hround hv hode hcmp hD hheat hb
  obtain ⟨A, hA, htr⟩ := htrace 0
  obtain ⟨Cs, _, δs, hδs, hslow⟩ :=
    exists_taperedSlow_reciprocal_exterior_value_le hc hc₁ hrec hℓ hm P T v ha hε hε₁
      hα hα₁ hround hv hode hcmp hD hheat hA (fun u y ↦ by
        simpa only [scaledSphereWord] using htr u [] (by simp) y) hb
  let I := {u : ι // ε u < min δw δs}
  have hgeom (u : ι) (y : UnitSphere) (hy : dist y ((P u).centers (k u)) ≤ 4 * D u / J u) :
      let x := frameProjection ((P u).centers (k u)) (J u • (y : Space))
      frameChartPlanarNorm x ≤ 4 * D u ∧
        sphereNormalize (frameChart ((P u).centers (k u)) (J u) x) = y := by
    intro x
    have hp := zero_lt_one.trans_le (P u).radius_ge_one
    have he := frameChart_frameProjection_of_mem_inward_taper (P u) (k u) y hy
    refine ⟨?_, by rw [he, sphereNormalize_pos_smul y hp]⟩
    have hm := frameChart_planarNorm_le_chord ((P u).centers (k u)) (J u) x
    rw [← dist_eq_norm, he, dist_smul₀, Real.norm_eq_abs, abs_of_pos hp] at hm
    have hdist : J u * dist y ((P u).centers (k u)) ≤ 4 * D u := by
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp hy
    exact hm.trans hdist
  have hsl (u : I) (x : ℝ × ℝ) (hx : x ∈ X u) : 1 / 4 ≤ S u (B u, x) := by
    obtain ⟨y, hy, hk, rfl⟩ := hx
    have hg := hgeom u y hk
    rw [hSphys u _ (hg.1.trans_lt (by linarith only [hD u])), hg.2]
    exact (by
      simpa only [B, mul_one, Rslow] using
        (hslow u (u.property.trans_le (min_le_right _ _)) y hy).1)
  let γ := 2 * ℓ - aStar / ((Λ : ℝ) ^ 2 * N)
  let F (u : ι) (z : Space) := (Rslow u (B u, z) - (B u)⁻¹) / ε u ^ 2 - γ
  have hF (u : ι) : ContDiff ℝ ∞ (F u) := by
    have ha₀ : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
    have hB : a u ≤ B u := (ha u).2.trans (le_add_of_nonneg_right (by positivity))
    have hg := contDiffOn_inwardRadialPotential (hα u) (mul_pos (sq_pos_of_pos (hε u)) hℓ) (hv u)
    have hg' : ContDiffOn ℝ ∞ (inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)) (Ici (a u)) :=
      hg.mono (fun _ ht ↦ ha₀.trans_le ht)
    have hRsl := contDiffOn_slow_radial (smooth_slow_tapered (P u) (T u) hg' r (ε u) (radialCut (ε u)))
    have hs := hRsl.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ ↦ ⟨hB, mem_univ _⟩)
    exact ((hs.sub contDiff_const).div_const _).sub contDiff_const
  have hchart (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u : I, ∀ x ∈ X u,
      ‖iteratedFDeriv ℝ n (fun z ↦ (S u (B u, z) - (B u)⁻¹) / ε u ^ 2 - γ) x‖ ≤
        C * ε u ^ (1 / 256 : ℝ) := by
    obtain ⟨A, hA, ht⟩ := htrace n
    obtain ⟨C, hC, hf⟩ := hword n A hA ht
    obtain ⟨K, hK, hchart⟩ := exists_norm_iteratedFDeriv_sphere_frameChart_le n
    refine ⟨K * C, mul_nonneg hK hC, ?_⟩
    intro u x hx
    obtain ⟨y, hy, hk, rfl⟩ := hx
    let p := (P u).centers (k u)
    let x := frameProjection p (J u • (y : Space))
    have hp := zero_lt_one.trans_le (P u).radius_ge_one
    have hgeo := hgeom u y hk
    have hxd : x ∈ frameChartDisk (5 * D u) := hgeo.1.trans_lt (by linarith only [hD u])
    have hxhalf : frameChartPlanarNorm x ≤ J u / 2 :=
      hgeo.1.trans (by linarith only [hDJ u, hD u])
    have hl : (fun z ↦ (S u (B u, z) - (B u)⁻¹) / ε u ^ 2 - γ) =ᶠ[𝓝 x]
        (fun z ↦ F u (sphereNormalize (frameChart p (J u) z) : UnitSphere)) := by
      filter_upwards [(isOpen_frameChartDisk (by positivity [hD u])).mem_nhds hxd] with z hz
      exact congrArg (fun q : ℝ ↦ (q - (B u)⁻¹) / ε u ^ 2 - γ) (hSphys u z hz)
    change ‖iteratedFDeriv ℝ n (fun z ↦ (S u (B u, z) - (B u)⁻¹) / ε u ^ 2 - γ) x‖ ≤ _
    rw [(hl.iteratedFDeriv ℝ n).eq_of_nhds]
    have hh := hchart p hp (P u).radius_ge_one (hF u) (fun _ ↦ rfl) x hxhalf
      (mul_nonneg hC (Real.rpow_nonneg (hε u).le _)) (fun w hw ↦ by
        rw [hgeo.2]
        simpa only [F, γ, B, mul_one, Rslow] using hf u
          (u.property.trans_le (min_le_left _ _)) w hw y hy)
    simpa only [div_self hp.ne', one_pow, mul_one, mul_assoc] using hh
  have hrecip := exists_normalized_reciprocal_error_jet_bound
    (ε := fun u : I ↦ ε u) (fun u ↦ hε u) (fun u ↦ hε₁ u) (fun u : I ↦ X u)
    (fun u : I ↦ fun x ↦ S u (B u, x))
    (fun u ↦ (hS u).comp (contDiff_const.prodMk contDiff_id)) (fun u ↦ hS₀ u) hsl γ
    (fun n ↦ by simpa only [B, mul_one] using hchart n)
  obtain ⟨δr, hδr, hrapid⟩ := exists_rapid_inwardPacket_exterior_Gamma_sub_slow_reciprocal
    (c₀ := 1) (ε := fun u : I ↦ ε u) (fun u : I ↦ P u) (fun u : I ↦ k u)
    (fun u : I ↦ R u) (fun u : I ↦ S u) (fun u : I ↦ hε u) (fun u : I ↦ hε₁ u)
    (fun u : I ↦ hR u) (fun u : I ↦ hS u)
    (fun u x hx ↦ hsize u x hx) (fun u ↦ hS₀ u)
    (fun u x hx ↦ hsl u x hx) (fun u ↦ hU u)
    (fun u ↦ hp₁ u) (fun u ↦ hp₂ u) (fun u ↦ hH u) (fun u ↦ hheight u)
    (fun u x hx θ ↦ ⟨(lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (hV₀ u x hx θ)).ne', hS₀ u x⟩)
    (fun n ↦ by obtain ⟨C, b, hC, h⟩ := hj n; exact ⟨C, b, hC, fun u ↦ h u⟩)
    (by
      refine ⟨4, 0, by norm_num, fun u x hx θ ↦ ?_⟩
      have hinv {z : ℝ} (hz : 1 / 4 ≤ z) : |z⁻¹| ≤ 4 := by
        have hzp : 0 < z := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hz
        rw [abs_of_pos (inv_pos.mpr hzp), ← show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
        exact (inv_le_inv₀ hzp (by norm_num)).2 hz
      simpa only [B, pow_zero, mul_one] using
        And.intro (hinv (hV₀ u x hx θ)) (hinv (hsl u x hx)))
    (fun n q ↦ by obtain ⟨C, hC, h⟩ := hfast n q; exact ⟨C, hC, fun u ↦ h u⟩)
    (fun n ↦ by obtain ⟨C, b, hC, h⟩ := hseg n; exact ⟨C, b, hC, fun u ↦ h u⟩)
  let G (u : I) := inwardInitialGamma (J u) (ε u) 1 N Λ (R' u) (Q' u)
  let V (u : I) (x : ℝ × ℝ) := (B u - 1 / S u (B u, x)) / ε u ^ 2
  have hGs (u : I) : ContDiff ℝ ∞ (G u) := by
    have hR' : ContDiff ℝ ∞ (R' u) := (hR u).comp (contDiff_fst.prodMk
      (contDiff_snd.snd.prodMk contDiff_snd.fst))
    have hQ' : ContDiff ℝ ∞ (Q' u) := by
      have henv := ((P u).envelope_smooth (k u)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ × ℝ))
      unfold Q' Q incidentAmplitude angularPotential
      exact ContDiff.sum fun j _ ↦ (((contDiff_const.mul henv).div_const _).div_const _).mul
        ((contDiff_angularSin N j).comp contDiff_fst)
    let b := inwardInitialHeight (ε u) 1 N Λ (R' u) (Q' u)
    have hbs : ContDiff ℝ ∞ b := by
      change ContDiff ℝ ∞ (fun z ↦ 1 + ε u ^ 2 * (Q' u z + 1) + H u z)
      exact (contDiff_const.add (contDiff_const.mul (hQ'.add contDiff_const))).add (hH u)
    let d (j : Fin 4) (z : (ℝ × ℝ) × (ℝ × ℝ)) :=
      fderiv ℝ b z (chartDirections (ε u) N Λ j z)
    have hd j : ContDiff ℝ ∞ (d j) :=
      ((hbs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_chartDirections (ε u) N Λ j))
    have hvel := hR'.comp (hbs.prodMk contDiff_id)
    have ht : ContDiff ℝ ∞ (inwardInitialRoundTilt (J u) (ε u) 1 N Λ (R' u) (Q' u)) := by
      change ContDiff ℝ ∞ (fun z ↦ b z - 1 / R' u (b z, z) - d 0 z / ε u +
        (d 1 z ^ 2 + d 2 z ^ 2 - (J u ^ 2)⁻¹ * d 3 z ^ 2) / (4 * ε u ^ 2))
      exact (((hbs.sub (contDiff_const.div hvel (hheight u))).sub ((hd 0).div_const _)).add
        (((((hd 1).pow 2).add ((hd 2).pow 2)).sub (contDiff_const.mul ((hd 3).pow 2))).div_const _))
    exact ((contDiff_inward_angularMean ht).div_const _).neg
  have hVs (u : I) : ContDiff ℝ ∞ (V u) :=
    (contDiff_const.sub (contDiff_const.div ((hS u).comp (contDiff_const.prodMk contDiff_id))
      (hS₀ u))).div_const _
  have hsum (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u : I, ε u ≤ δr → ∀ x ∈ X u,
      ‖iteratedFDeriv ℝ n (fun z ↦ G u z + γ) x‖ ≤ C * ε u ^ (1 / 256 : ℝ) := by
    obtain ⟨Cr, hCr, hr⟩ := hrapid n (1 / 256)
    obtain ⟨Cs, hCs, hs⟩ := hrecip n
    refine ⟨Cr + Cs, add_nonneg hCr hCs, ?_⟩
    intro u hu x hx
    have h₁ : ‖iteratedFDeriv ℝ n (fun z ↦ G u z + V u z) x‖ ≤ Cr * ε u ^ (1 / 256 : ℝ) :=
      hr u hu x hx
    have h₂ : ‖iteratedFDeriv ℝ n (fun z ↦ -V u z + γ) x‖ ≤ Cs * ε u ^ (1 / 256 : ℝ) := by
      simpa only [V, B, mul_one, neg_div] using hs u x hx
    rw [show (fun z ↦ G u z + γ) =
        (fun z ↦ (G u z + V u z) + (-V u z + γ)) from funext fun _ ↦ by ring,
      fun_iteratedFDeriv_add_apply (((hGs u).add (hVs u)).contDiffAt.of_le (by simp))
        (((hVs u).neg.add contDiff_const).contDiffAt.of_le (by simp)), add_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  obtain ⟨C, hC, hzero⟩ := hsum 0
  obtain ⟨η, hη, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (small_at_zero_rpow C (by norm_num : (0 : ℝ) < 1 / 256) (half_pos hγ))
  refine ⟨min (min δr (min δw δs)) η, lt_min (lt_min hδr (lt_min hδw hδs)) hη, ?_, ?_⟩
  · intro n
    obtain ⟨C, hC, h⟩ := hsum n
    refine ⟨C, hC, fun u hu x hx ↦ ?_⟩
    let i : I := ⟨u, hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hh := h i (hu.le.trans ((min_le_left _ _).trans (min_le_left _ _))) x hx
    change ‖iteratedFDeriv ℝ n (fun z ↦ G i z - (aStar / ((Λ : ℝ) ^ 2 * N) - 2 * ℓ)) x‖ ≤ _
    rw [show (fun z ↦ G i z - (aStar / ((Λ : ℝ) ^ 2 * N) - 2 * ℓ)) =
      (fun z ↦ G i z + γ) from funext fun _ ↦ by dsimp only [γ]; ring]
    exact hh
  · intro u hu x hx
    let i : I := ⟨u, hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hh := hzero i (hu.le.trans ((min_le_left _ _).trans (min_le_left _ _))) x hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hh
    have hm := (abs_le.mp (hh.trans (hsmall ⟨hε u, hu.trans_le (min_le_right _ _)⟩))).1
    change -((aStar / ((Λ : ℝ) ^ 2 * N) - 2 * ℓ) / 2) ≤ G i x + γ at hm
    change (aStar / ((Λ : ℝ) ^ 2 * N) - 2 * ℓ) / 2 ≤ G i x
    dsimp only [γ] at hm
    linarith only [hm]

end InwardSequenceStage

/-- The selected collar history supplies the exterior slow velocity
coefficient at the same stage as its physical packet construction. -/
theorem exists_inward_selected_exterior_slow_velocity_words (n : ℕ) (accuracy : ℝ) :
    ∃ (aStar : ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N), Λ₀ ≤ Λ →
      ∃ hΛ : 4 ≤ Λ, ∀ (d : ℝ), 1 ≤ d →
        let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
        let A := incidentLabels hN₀ hΛ
        let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
        ∃ (m : ℕ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ 0 < ℓ ∧
          let r := 2 * m - 2
          inwardCoreResidualStage n (max 2 accuracy) ≤ r ∧
          let I := Ioo (0 : ℝ) ε₀
          let ε : I → ℝ := Subtype.val
          let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
          let D := fun u => ε u ^ (-1 / 256 : ℝ)
          let D₁ := fun u => ε u ^ (-1 / 128 : ℝ)
          ∃ exponent : I → ℕ,
            let α := fun u => 2 / ((exponent u : ℝ) - 1)
            let J := fun u => nullSphereRadius (α u * (ε u ^ 2 * ℓ))
            ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
              (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
              (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
              (v : I → ℝ → ℝ),
              (∀ u, InwardSequenceStage.History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u)
                hN₀ hΛ (fun _ ↦ p u) c ℓ r (S u)) ∧
              ∃ η > (0 : ℝ), ∀ j : ℕ, ∃ C ≥ (0 : ℝ),
                ∀ u, ε u < η → ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ j →
                ∀ y : UnitSphere,
                  (∀ k q, q ∈ (P u).packets k → (d / 10 + 1) / J u ≤ dist y q) →
                  let B := 1 + ε u ^ 2
                  let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
                  let R := inwardGraphRadial (a u) (inwardTaperedGraph (radialCut (ε u)) Gb
                    (fun z : ℝ × Space ↦ (S u r).sphereSlow (P u) r (ε u) (z.1, z.2, 0)))
                  |scaledSphereWord (J u) w (fun x ↦ (R (B, (x : Space)) - B⁻¹) / ε u ^ 2 -
                    (2 * ℓ - aStar / ((Λ : ℝ) ^ 2 * N))) y| ≤ C * ε u ^ (1 / 256 : ℝ) := by
  obtain ⟨aStar, Λ₀, hStar, hStar₁, hΛ₀, hs⟩ :=
    exists_inward_sign_history_with_exterior_collar_trace n (max 2 accuracy)
  refine ⟨aStar, Λ₀, hStar, hStar₁, hΛ₀, ?_⟩
  intro N Λ hN hlarge
  obtain ⟨hΛ, hh⟩ := hs hN hlarge
  refine ⟨hΛ, ?_⟩
  intro d hd hN₀ A ℓ
  obtain ⟨m, c, ε₀, hε₀, hℓ, hstage, hm, hacc, hc, hc₁, hrec, exponent, hscale,
    P, p, H₀, S, v, hD, ha₀, hquarter, hist, hinit, hforcing, hslow₀, hheat, hstepHeat,
    hweighted, hsharp, hword, hlead, hv, hV, hres, hcollar⟩ := hh d hd
  refine ⟨m, c, ε₀, hε₀, hℓ, hstage, exponent, P, p, S, v, hist, ?_⟩
  let I := Ioo (0 : ℝ) ε₀
  let ε : I → ℝ := Subtype.val
  let a := fun u : I ↦ 1 - ε u ^ (1 / 8 : ℝ)
  let α := fun u : I ↦ 2 / ((exponent u : ℝ) - 1)
  let r := 2 * m - 2
  have hε (u : I) : 0 < ε u := u.property.1
  have hε₁ (u : I) : ε u ≤ 1 := (hscale u).2.2.2.2.2.1
  have ha (u : I) : a u ∈ Icc (1 / 2 : ℝ) 1 :=
    Ico_subset_Icc_self ((hscale u).2.2.2.2.2.2.2.2.2.1)
  have hα (u : I) : 0 < α u := (hscale u).2.2.2.1
  have hαhalf (u : I) : α u < 1 / 2 := by
    have hfive : (5 : ℝ) < (exponent u : ℝ) := Nat.cast_lt.mpr (hscale u).2.1
    exact (div_lt_iff₀ (by linarith only [hfive])).2 (by linarith only [hfive])
  have hRad (u : I) := radial_comparison_of_smooth_axis_solution (hα u)
    ((hαhalf u).trans (by norm_num)) (hv u).1 (hv u).2.2.1 (hv u).2.2.2.2
  have hmR : (3 : ℝ) ≤ m := by
    calc
      (3 : ℝ) = 2 + 1 := by norm_num
      _ ≤ max 2 accuracy + 1 := add_le_add (le_max_left _ _) le_rfl
      _ ≤ m := hacc
  have hm₃ : 3 ≤ m := Nat.cast_le.mp (show ((3 : ℕ) : ℝ) ≤ (m : ℝ) from hmR)
  obtain ⟨δ, hδ, h⟩ := InwardSequenceStage.exists_taperedSlow_velocity_exterior_word_le
    hc hc₁ hrec hℓ hm₃ P (fun u ↦ S u r) v ha hε hε₁ hα hαhalf
    (fun u ↦ (hscale u).2.2.2.2.1) (fun u ↦ (hv u).1)
    (fun u t ht ↦ (hRad u t ht).1) (fun u t ht ↦ (hRad u t ht).2) hD
    (fun u ↦ by rw [hslow₀ u r le_rfl]; exact (hheat u).2)
    (fun j b ↦ by
      obtain ⟨C, hC, _, hb⟩ := hweighted j 0 b 0
      exact ⟨C, hC, hb r le_rfl⟩)
  refine ⟨δ, hδ, fun j ↦ ?_⟩
  obtain ⟨A', hA', htr⟩ := hword j
  exact h j A' hA' (fun u w hw y ↦ htr u r le_rfl w hw y)


namespace InwardSequenceStage

/-- Normal extension of the slow packet preserves its actual tapered
radial velocity on the sphere of physical radius `J`. -/
theorem inwardGraphRadial_physicalSlow_eq_on_sphere
    {a aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d)
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (r : ℕ) (e K : ℝ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    {t : ℝ} (ht : a ≤ t) (y : UnitSphere) (θ : ℝ × ℝ) :
    inwardGraphRadial a (inwardTaperedGraph K Gb (T.physicalSlow P r e)) (t, J • (y : Space), θ) =
      inwardGraphRadial a (inwardTaperedGraph K Gb
        (fun z : ℝ × Space ↦ T.sphereSlow P r e (z.1, z.2, 0))) (t, (y : Space)) := by
  have hJ := (zero_lt_one.trans_le P.radius_ge_one).ne'
  rw [inwardGraphRadial_eq_derivWithin (contDiffOn_inwardTaperedGraph hGb
      (T.contDiffOn_physicalSlow P r e)) ht,
    inwardGraphRadial_eq_derivWithin (smooth_slow_tapered P T hGb r e K) ht]
  have he : (fun s : ℝ ↦ inwardTaperedGraph K Gb (T.physicalSlow P r e) (s, J • (y : Space), θ)) =
      fun s : ℝ ↦ inwardTaperedGraph K Gb
        (fun z : ℝ × Space ↦ T.sphereSlow P r e (z.1, z.2, 0)) (s, (y : Space)) := by
    funext s
    simp only [inwardTaperedGraph, physicalSlow, smul_smul, inv_mul_cancel₀ hJ,
      one_smul, sphereJointNormalExtension_coe, sphereSlow]
  rw [he]


end InwardSequenceStage

end NLW
