module

public import NLW.Acoustic.SeedInnerAlgebra
public import NLW.Acoustic.OuterChartDataModelScaled
public import NLW.Acoustic.SeedTaperInwardWave
import all NLW.Acoustic.OuterChartDataModelScaled
import all NLW.Acoustic.OuterChartDataNearResidual
import NLW.Acoustic.OuterChartDataNearResidual
import NLW.Acoustic.SeedTaperSlice
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward potential near `κ = 1`

Section 3.4, (3.30) and Section 4.2. In the variable `x = (κ - 1) / ε` the inward potential of a
history belongs to the algebra on `|x| < 2`: its derivative in `x` is `ε / 2` times the velocity,
and it is `ε²` times the correction at `x = 0`. So each derivative in the null height costs a factor
`ε⁻¹`, and the words of the potential through order `n` near `κ = 1` are at most a constant times
`ε⁻ⁿ`. The power does not depend on the stage of the history. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "MixedLetter" => AcousticMixedLetter

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K}

/-- The words of a family read in the scaled variable: every derivative in the null height gives a
factor `ε`. -/
theorem seedInnerWord_near {G : K → Lift → ℝ}
    (hG : ∀ k, ∀ q ∈ A.dom k, ContDiffAt ℝ ∞ (G k) (outerChartNearPoint (A.eps (A.base k)) q)) (w : List MixedLetter) :
    ∀ k, ∀ q ∈ A.dom k, A.seedInnerWord (fun k q ↦ G k (outerChartNearPoint (A.eps (A.base k)) q)) w k q =
      A.eps (A.base k) ^ w.count none * A.seedInnerWord G w k (outerChartNearPoint (A.eps (A.base k)) q) := by
  induction w with
  | nil => exact fun k q _ ↦ by rw [List.count_nil, pow_zero, one_mul]; rfl
  | cons l w ih =>
    intro k q hq
    let e := A.eps (A.base k)
    let S : Lift → ℝ := A.seedInnerWord (fun k q ↦ G k (outerChartNearPoint (A.eps (A.base k)) q)) w k
    have hs : DifferentiableAt ℝ (A.seedInnerWord G w k) (outerChartNearPoint e q) :=
      (contDiffAt_seedInnerWord (p := outerChartNearPoint e q) hq.1.2 (hG k q hq) w).differentiableAt (by simp)
    have he : S =ᶠ[𝓝 q] fun p ↦ e ^ w.count none * (A.seedInnerWord G w k ∘ outerChartNearPoint e) p := by
      filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp using ih k p hp
    have hd (v : Lift) : fderiv ℝ S q v = e ^ w.count none * fderiv ℝ (A.seedInnerWord G w k) (outerChartNearPoint e q)
        (nearDir e v) := by
      rw [he.fderiv_eq]
      exact DFunLike.congr_fun ((hs.hasFDerivAt.comp q (near_hasFDerivAt e q)).const_mul (e ^ w.count none)).fderiv v
    rcases l with _ | i | i
    · have h₁ : nearDir e ((1, 0), 0) = e • (((1, 0), 0) : Lift) :=
        Prod.ext (Prod.ext rfl (smul_zero e).symm) (smul_zero e).symm
      change fderiv ℝ S q ((1, 0), 0) = e ^ (none :: w).count none * fderiv ℝ (A.seedInnerWord G w k) _ ((1, 0), 0)
      rw [hd, h₁, map_smul, smul_eq_mul, List.count_cons_self, pow_succ]
      ring
    · have h₁ : nearDir e (0, if i = 0 then ((1, 0) : Angles) else (0, 1)) = (0, if i = 0 then ((1, 0) : Angles) else (0, 1)) :=
        Prod.ext (Prod.ext (mul_zero e) rfl) rfl
      change 2 * Real.pi * fderiv ℝ S q (0, _) = e ^ (some (.inl i) :: w).count none *
        (2 * Real.pi * fderiv ℝ (A.seedInnerWord G w k) _ (0, _))
      rw [hd, h₁, List.count_cons_of_ne (by simp)]
      ring
    · have h₁ : nearDir e (A.rotDir (i, i + 1) k q) = A.rotDir (i, i + 1) k q := Prod.ext (Prod.ext (mul_zero e) rfl) rfl
      change fderiv ℝ S q (A.rotDir (i, i + 1) k q) = e ^ (some (.inr i) :: w).count none *
        fderiv ℝ (A.seedInnerWord G w k) _ (A.rotDir (i, i + 1) k (outerChartNearPoint e q))
      rw [hd, h₁, List.count_cons_of_ne (by simp)]
      rfl

end SeedTaperAtlas

namespace SeedTaperHistory

open SeedTaperAtlas

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- Section 3.4, (3.31): the inward potential in the scaled variable belongs to the algebra on `|x|
< 2`. -/
theorem seedInnerNear_good (hℓ : 0 < seedTaperEll N Λ aStar) :
    H.family.atlas.Good fun k q ↦ H.potential k (outerChartNearPoint k.1.eps q) := by
  let S := H.family.atlas
  let F : H.family.ChartIndex → Lift → ℝ := fun k q ↦ H.potential k (outerChartNearPoint k.1.eps q)
  have hsm : ∀ k, ∀ q ∈ S.dom k, ContDiffAt ℝ ∞ (H.potential k) (outerChartNearPoint k.1.eps q) := fun k q hq ↦
    H.potential_contDiffAt hℓ hq.1.2 (H.slab_mem hq).1
  have hc := H.correction_good
  have he := Good.eps S
  -- The function is smooth and periodic in the angles.
  have hreg : SeedTaperReg S.toSeedTaperWindow F := by
    have h₁ : SeedTaperReg S.toSeedTaperWindow fun k q ↦ k.1.eps * (k.1.eps * H.correction k q) := (he.mul hc).reg
    have h₂ (k : H.family.ChartIndex) (z : ℝ × (ℝ × ℝ)) (hz : z ∈ S.slab k) (α : Angles) : F k (z, α) =
        H.radialPotential k.1 (1 + k.1.eps * z.1) + k.1.eps * (k.1.eps * H.correction k (z, α)) := by
      refine (H.potential_eq (q := (z, α)) hz.2).trans ?_
      ring
    refine ⟨fun k q hq ↦ ?_, fun k z hz t s ↦ ?_, fun k z hz s t ↦ ?_⟩
    · have h₃ : ContDiffAt ℝ ∞ (outerChartNearPoint k.1.eps) q := by
        unfold outerChartNearPoint
        fun_prop
      exact ((hsm k q hq).comp q h₃).contDiffWithinAt
    · beta_reduce
      rw [h₂ k z hz, h₂ k z hz]
      exact congrArg (_ + ·) (h₁.per₁ k z hz t s)
    · beta_reduce
      rw [h₂ k z hz, h₂ k z hz]
      exact congrArg (_ + ·) (h₁.per₂ k z hz s t)
  -- The derivative in the scaled variable.
  have hdx : ∀ k, ∀ q ∈ S.dom k, seedTaperDir ((1, 0), 0) F k q = k.1.eps * (1 / 2 * (1 + k.1.eps * H.wave k q)) := by
    intro k q hq
    have h₁ := ((hsm k q hq).differentiableAt (by simp)).hasFDerivAt.comp q (near_hasFDerivAt k.1.eps q)
    have h₂ : nearDir k.1.eps ((1, 0), 0) = k.1.eps • (((1, 0), 0) : Lift) :=
      Prod.ext (Prod.ext rfl (smul_zero _).symm) (smul_zero _).symm
    refine (DFunLike.congr_fun h₁.fderiv ((1, 0), 0)).trans ?_
    change fderiv ℝ (H.potential k) (outerChartNearPoint k.1.eps q) (nearDir k.1.eps ((1, 0), 0)) = _
    have h₃ := H.velocity_wave hℓ hq
    change 2 * fderiv ℝ (H.potential k) (outerChartNearPoint k.1.eps q) ((1, 0), 0) = _ at h₃
    rw [h₂, map_smul, smul_eq_mul]
    linear_combination (k.1.eps / 2) * h₃
  have hdg : S.Good (seedTaperDir ((1, 0), 0) F) := (he.mul ((Good.const S (1 / 2)).mul
    ((Good.const S 1).add (he.mul (H.wave_good hℓ))))).congr hdx
  -- The value at `κ = 1`.
  have h₀ : S.Good (seedTaperZero F) := (he.mul hc.zero_slice).congr fun k q hq ↦ by
    have hm : (((0, q.1.2), q.2) : Lift) ∈ S.dom k := ⟨⟨⟨(S.lo_lt k).trans (by norm_num), S.hi_pos⟩, hq.1.2⟩, mem_univ _⟩
    have h₁ := H.potential_eq (k := k) (q := ((0, q.1.2), q.2)) hq.1.2
    have h₂ : H.radialPotential k.1 1 = 0 := inwardRadialPotential_one _ _ _
    refine h₁.trans ?_
    change H.radialPotential k.1 (1 + k.1.eps * 0) + _ = _
    rw [mul_zero, add_zero, h₂, zero_add, sq, mul_assoc]
    rfl
  exact (h₀.add ((good_radius S).mul (hdg.avg 0))).congr fun k q hq ↦ hreg.eq_zero_add hq

/-- The words of the inward potential in a chart at the null heights `|κ - 1| ≤ ε` are at most
`C ε⁻ⁿ` through order `n`. -/
theorem exists_seedInnerNear_word_le (hℓ : 0 < seedTaperEll N Λ aStar) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : H.family.ChartIndex) (p : Lift), p.1.2 ∈ H.family.atlas.disk k → |p.1.1 - 1| ≤ k.1.eps →
      ∀ w : List MixedLetter, w.length ≤ n → |H.family.atlas.seedInnerWord H.potential w k p| ≤ C * (k.1.eps ^ n)⁻¹ := by
  let S := H.family.atlas
  have hF := H.seedInnerNear_good hℓ
  have h (w : List MixedLetter) := ((hF.seedInner_word w).1 0).exists_abs_le
  choose D hD b hb using h
  have hfin : {w : List MixedLetter | w.length ≤ n}.Finite := List.finite_length_le MixedLetter n
  have h₀ (w : List MixedLetter) : 0 ≤ D w * 4 ^ b w := mul_nonneg (hD w) (by positivity)
  refine ⟨∑ w ∈ hfin.toFinset, D w * 4 ^ b w, Finset.sum_nonneg fun w _ ↦ h₀ w, fun k p hp hκ w hw ↦ ?_⟩
  have hε := k.1.eps_pos
  have hε₁ : k.1.eps ≤ 1 := S.eps_le_one k.1
  let q : Lift := (((p.1.1 - 1) / k.1.eps, p.1.2), p.2)
  have hx : |(p.1.1 - 1) / k.1.eps| ≤ 1 := by
    rw [abs_div, abs_of_pos hε, div_le_one hε]
    exact hκ
  have hx' := abs_le.mp hx
  have hq : q ∈ S.dom k := by
    refine ⟨⟨⟨?_, ?_⟩, hp⟩, mem_univ _⟩
    · change (-2 : ℝ) < _
      linarith only [hx'.1]
    · change _ < (2 : ℝ)
      linarith only [hx'.2]
  have hpq : outerChartNearPoint k.1.eps q = p := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change 1 + k.1.eps * ((p.1.1 - 1) / k.1.eps) = p.1.1
    rw [mul_div_cancel₀ _ hε.ne']
    ring
  have h₁ := seedInnerWord_near (A := S) (G := H.potential) (fun k q hq ↦
    H.potential_contDiffAt hℓ hq.1.2 (H.slab_mem hq).1) w k q hq
  change _ = k.1.eps ^ w.count none * S.seedInnerWord H.potential w k (outerChartNearPoint k.1.eps q) at h₁
  rw [hpq] at h₁
  have hc : 0 < k.1.eps ^ w.count none := pow_pos hε _
  have h₂ : k.1.eps ^ n ≤ k.1.eps ^ w.count none := pow_le_pow_of_le_one hε.le hε₁ ((List.count_le_length).trans hw)
  rw [← div_eq_mul_inv, le_div_iff₀' (pow_pos hε n)]
  calc _ ≤ k.1.eps ^ w.count none * |S.seedInnerWord H.potential w k p| := mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
    _ = |S.seedInnerWord (fun k q ↦ H.potential k (outerChartNearPoint (S.eps (S.base k)) q)) w k q| := by
        rw [h₁, abs_mul, abs_of_pos hc]
    _ ≤ D w * S.wt q ^ b w := hb w k q hq
    _ ≤ D w * 4 ^ b w := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (S.one_le_wt hq)) ?_ _) (hD w)
        change (1 : ℝ) + 2 - (p.1.1 - 1) / k.1.eps ≤ 4
        linarith only [hx'.1]
    _ ≤ _ := Finset.single_le_sum (f := fun w ↦ D w * 4 ^ b w) (fun w _ ↦ h₀ w) (hfin.mem_toFinset.mpr hw)

end SeedTaperHistory

end NLW
