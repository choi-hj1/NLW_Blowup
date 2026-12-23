module

public import NLW.Acoustic.SeedInnerDensity
public import NLW.Acoustic.SeedTaperLeft
public import NLW.Angular.LayerLogEndpoint
import all NLW.Angular.LayerLogEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The correction of the graphs on the logarithmic interval

Section 4.1, (4.8). For `r < 0` a further term of order `ε⁴` is added to the graphs here, so that
the nonconstant part of the time coefficient is `O(ε)` uniformly on the logarithmic interval. The
corrected graphs are the moving graphs read at the radius `r + ε² d`. The function `d` is the time
inverse of the part of order `ε` of the time coefficient, with a cutoff which is one for `r ≤ -2`
and zero for `r ≥ -1`, a cutoff near the left end of the interval, and a factor which bounds `ε²
|d|` by `1 / 4`. The function `R̂₀` is that of (4.11). -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The cutoff of the correction: one for `left + 5 / 4 ≤ r ≤ -2`, zero for `r ≥ -1` and for
`r ≤ left + 1 / 4`. -/
@[expose] def seedInnerCut (k : K) (q : Lift) : ℝ :=
  (1 - layerLeftCutoff (A.left (A.base k) + 1 / 4) q.1.1) * layerLeftCutoff (-2) q.1.1

/-- The factor which bounds the correction. -/
@[expose] def seedInnerDamp (a : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (1 + 4 * (A.eps (A.base k) ^ 2 * seedTaperTimeInv A.time a k q) ^ 2)⁻¹

/-- The change `d` of the radius for the part `a` of order `ε` of the time coefficient. -/
@[expose] def seedInnerMove (a : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  A.seedInnerCut k q * (seedTaperTimeInv A.time a k q * A.seedInnerDamp a k q)

variable {A} {a : K → Lift → ℝ}

private theorem leftCutoff_mem (r₀ r : ℝ) : layerLeftCutoff r₀ r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem seedInnerCut_good : A.Good A.seedInnerCut :=
  ((Good.const A 1).sub (A.leftCutoff_good fun i ↦ A.left i + 1 / 4)).mul (A.leftCutoff_good fun _ ↦ -2)

theorem seedInnerCut_slow : SeedTaperSlow A.toSeedTaperWindow A.seedInnerCut := fun _ _ _ _ _ ↦ rfl

theorem seedInnerCut_mem (k : K) (q : Lift) : A.seedInnerCut k q ∈ Icc (0 : ℝ) 1 := by
  have h₁ : layerLeftCutoff (A.left (A.base k) + 1 / 4) q.1.1 ∈ Icc (0 : ℝ) 1 := leftCutoff_mem _ _
  have h₂ : layerLeftCutoff (-2) q.1.1 ∈ Icc (0 : ℝ) 1 := leftCutoff_mem _ _
  exact ⟨mul_nonneg (sub_nonneg.mpr h₁.2) h₂.1,
    (mul_le_of_le_one_left h₂.1 (by linarith only [h₁.1])).trans h₂.2⟩

theorem seedInnerCut_eq_zero {k : K} {q : Lift} (h : q.1.1 ≤ A.left (A.base k) + 1 / 4 ∨ -1 ≤ q.1.1) :
    A.seedInnerCut k q = 0 := by
  rcases h with h | h
  · rw [seedInnerCut, layerLeftCutoff_eq_one h, sub_self, zero_mul]
  · rw [seedInnerCut, layerLeftCutoff_eq_zero (r₀ := -2) (by linarith only [h]), mul_zero]

theorem seedInnerCut_eq_of_left {k : K} {q : Lift} (h : A.left (A.base k) + 5 / 4 ≤ q.1.1) :
    A.seedInnerCut k q = layerLeftCutoff (-2) q.1.1 := by
  rw [seedInnerCut, layerLeftCutoff_eq_zero (by linarith only [h]), sub_zero, one_mul]

theorem seedInnerDamp_good (ha : A.Good a) : A.Good (A.seedInnerDamp a) := by
  have h₁ := (Good.eps_pow A 2).mul ha.timeInv
  have h₂ := (Good.const A 1).add ((Good.const A 4).mul (h₁.mul h₁))
  refine (h₂.congr fun k q _ ↦ ?_ : A.Good fun k q ↦
    1 + 4 * (A.eps (A.base k) ^ 2 * seedTaperTimeInv A.time a k q) ^ 2).inv one_pos fun k q _ ↦ ?_
  · change _ = 1 + 4 * (_ * _)
    rw [sq (A.eps (A.base k) ^ 2 * seedTaperTimeInv A.time a k q)]
  · exact le_add_of_nonneg_right (by positivity)

theorem seedInnerMove_good (ha : A.Good a) : A.Good (A.seedInnerMove a) :=
  seedInnerCut_good.mul (ha.timeInv.mul (seedInnerDamp_good ha))

private theorem abs_move_le (a : K → Lift → ℝ) (k : K) (q : Lift) :
    |A.eps (A.base k) ^ 2 * A.seedInnerMove a k q| ≤ 1 / 4 := by
  let x := A.eps (A.base k) ^ 2 * seedTaperTimeInv A.time a k q
  have h₁ : A.eps (A.base k) ^ 2 * A.seedInnerMove a k q = A.seedInnerCut k q * (x * (1 + 4 * x ^ 2)⁻¹) := by
    change _ * (_ * (_ * (1 + 4 * x ^ 2)⁻¹)) = _ * (_ * _ * _)
    ring
  have h₂ : |x * (1 + 4 * x ^ 2)⁻¹| ≤ 1 / 4 := by
    have h₃ : 0 < 1 + 4 * x ^ 2 := by positivity
    rw [abs_mul, abs_of_pos (inv_pos.mpr h₃), ← div_eq_mul_inv, div_le_iff₀ h₃]
    have h₄ := sq_nonneg (1 - 2 * |x|)
    have h₅ := sq_abs x
    nlinarith only [h₄, h₅]
  rw [h₁, abs_mul, abs_of_nonneg (seedInnerCut_mem k q).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (seedInnerCut_mem k q).2).trans h₂

/-- The correction is a small change of the radius. -/
theorem seedInnerMove_small (ha : A.Good a) : A.SeedInnerSmall (A.seedInnerMove a) := by
  refine ⟨seedInnerMove_good ha, fun k q _ ↦ (abs_move_le (A := A) a k q).trans (by norm_num), fun k q hq ↦ ?_⟩
  have h₁ := abs_le.mp (abs_move_le (A := A) a k q)
  have hlo := A.lo_eq k
  have hlt := A.lo_lt k
  have hh := A.hi_pos
  by_cases h : q.1.1 ≤ A.left (A.base k) + 1 / 4 ∨ -1 ≤ q.1.1
  · have h₂ : A.seedInnerRadius (A.seedInnerMove a) k q = q.1.1 := by
      rw [seedInnerRadius, seedInnerMove, seedInnerCut_eq_zero h, zero_mul, mul_zero, add_zero]
    rw [h₂]
    exact hq.1.1
  · rw [not_or, not_le, not_le] at h
    constructor
    · change A.lo k < q.1.1 + _
      linarith only [h.1, h₁.1, hlo]
    · change q.1.1 + _ < A.hi
      linarith only [h.2, h₁.2, hh]

/-- The time derivative of the correction is the part of `a` with nonzero angular frequency times
the cutoff, up to `ε²`. -/
theorem seedInnerMove_time (ha : A.Good a) : A.EqMod 2 (seedTaperDir (seedTaperTimeDir A.time) (A.seedInnerMove a))
    fun k q ↦ A.seedInnerCut k q * (a k q - seedTaperMean a k q) := by
  let D := seedTaperTimeDir A.time
  let e := seedTaperTimeInv A.time a
  let N := A.seedInnerDamp a
  have he : A.Good e := ha.timeInv
  have hN : A.Good N := seedInnerDamp_good ha
  have ho : A.Good fun k q ↦ a k q - seedTaperMean a k q := ha.sub ha.mean
  have hε := Good.eps_pow A 2
  -- `∂_Ω (e N) = ∂_Ω e + ε² E` with an explicit `E`.
  let P : K → Lift → ℝ := fun k q ↦ -(4 * (A.eps (A.base k) ^ 2 * (e k q * e k q)) * N k q)
  let E : K → Lift → ℝ := fun k q ↦ (a k q - seedTaperMean a k q) * P k q +
    e k q * -(8 * (A.eps (A.base k) ^ 2 * (e k q * (a k q - seedTaperMean a k q))) * (N k q * N k q))
  have hP : A.Good P := (((Good.const A 4).mul (hε.mul (he.mul he))).mul hN).neg
  have hE : A.Good E := (ho.mul hP).add (he.mul (((Good.const A 8).mul (hε.mul (he.mul ho))).mul (hN.mul hN)).neg)
  refine ⟨fun k q ↦ A.seedInnerCut k q * E k q, seedInnerCut_good.mul hE, fun k q hq ↦ ?_⟩
  have h₀ : seedTaperDir D e k q = a k q - seedTaperMean a k q := ((ha.reg.timeInv A.time_pos).2 k q hq).1
  have hcut : seedTaperDir D A.seedInnerCut k q = 0 := seedInnerCut_slow.dir_fast seedInnerCut_good.reg _ hq
  have hed := (he.reg.differentiableAt hq).hasFDerivAt
  have hb : (1 + 4 * (A.eps (A.base k) ^ 2 * e k q) ^ 2) ≠ 0 := by positivity
  have hNd : seedTaperDir D N k q = -(8 * A.eps (A.base k) ^ 4 * (e k q * (a k q - seedTaperMean a k q)) *
      (N k q * N k q)) := by
    have hu := hed.const_mul (A.eps (A.base k) ^ 2)
    have h₁ := ((hu.mul hu).const_mul 4).const_add 1
    have hb' : 1 + 4 * ((A.eps (A.base k) ^ 2 * e k q) * (A.eps (A.base k) ^ 2 * e k q)) ≠ 0 := by
      rw [← sq]
      exact hb
    have h₂ := (hasDerivAt_inv hb').comp_hasFDerivAt q h₁
    have h₆ : N k = (fun x ↦ x⁻¹) ∘ fun p ↦ 1 + 4 * ((A.eps (A.base k) ^ 2 * e k p) * (A.eps (A.base k) ^ 2 * e k p)) :=
      funext fun p ↦ by
        change (1 + 4 * (A.eps (A.base k) ^ 2 * e k p) ^ 2)⁻¹ = (1 + 4 * (_ * _))⁻¹
        rw [sq (A.eps (A.base k) ^ 2 * e k p)]
    have h₃ : seedTaperDir D N k q = -((1 + 4 * ((A.eps (A.base k) ^ 2 * e k q) * (A.eps (A.base k) ^ 2 * e k q))) ^ 2)⁻¹ *
        (4 * ((A.eps (A.base k) ^ 2 * e k q) * (A.eps (A.base k) ^ 2 * seedTaperDir D e k q) +
          (A.eps (A.base k) ^ 2 * e k q) * (A.eps (A.base k) ^ 2 * seedTaperDir D e k q))) := by
      change fderiv ℝ (N k) q D = _
      rw [h₆]
      exact DFunLike.congr_fun h₂.fderiv D
    have h₇ : N k q = (1 + 4 * ((A.eps (A.base k) ^ 2 * e k q) * (A.eps (A.base k) ^ 2 * e k q)))⁻¹ := congrFun h₆ q
    rw [h₃, h₀, h₇, sq (1 + _), mul_inv]
    ring
  have h₄ := ((seedInnerCut_good (A := A)).reg.differentiableAt hq).hasFDerivAt.mul
    (hed.mul (hN.reg.differentiableAt hq).hasFDerivAt)
  have h₅ : seedTaperDir D (A.seedInnerMove a) k q = A.seedInnerCut k q * (e k q * seedTaperDir D N k q +
      N k q * seedTaperDir D e k q) + e k q * N k q * seedTaperDir D A.seedInnerCut k q :=
    DFunLike.congr_fun h₄.fderiv D
  have hN₁ : N k q = 1 + A.eps (A.base k) ^ 2 * P k q := by
    change N k q = 1 + A.eps (A.base k) ^ 2 * -(4 * (A.eps (A.base k) ^ 2 * (e k q * e k q)) * N k q)
    have h₆ : N k q * (1 + 4 * (A.eps (A.base k) ^ 2 * e k q) ^ 2) = 1 := inv_mul_cancel₀ hb
    linear_combination h₆
  change seedTaperDir D (A.seedInnerMove a) k q = A.seedInnerCut k q * (a k q - seedTaperMean a k q) +
    A.eps (A.base k) ^ 2 * (A.seedInnerCut k q * ((a k q - seedTaperMean a k q) * P k q +
      e k q * -(8 * (A.eps (A.base k) ^ 2 * (e k q * (a k q - seedTaperMean a k q))) * (N k q * N k q))))
  rw [h₅, hcut, h₀, hNd]
  linear_combination (A.seedInnerCut k q * (a k q - seedTaperMean a k q)) * hN₁

end SeedTaperAtlas

namespace SeedTaperGraph

open SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} (g : SeedTaperGraph C)
  {R a₁ d : K → Lift → ℝ}

/-- The time coefficient on the graphs read at the radius `r + ε² d`, for `ε ≤ t`: if on the moving
graphs it is `Γ + R̂₀ + ε a₁`, then it becomes `Γ + R̂₀ + ε (a₁ - ∂_Ω d)` up to `ε²`. -/
theorem exists_seedInner_density_shift (h : A.SeedInnerSmall d) (ha : A.Good a₁) {t : ℝ}
    (hR : ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k, seedInnerDensity A R g.rise k q =
      C.gap k q + C.root k q + A.eps (A.base k) * a₁ k q) :
    ∃ E, A.Good E ∧ ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k,
      seedInnerDensity A (A.seedInnerShift d R) (A.seedInnerShift d g.rise) k q =
        C.gap k q + C.root k q + A.eps (A.base k) * (a₁ k q -
          seedTaperDir (seedTaperTimeDir A.time) d k q) + A.eps (A.base k) ^ 2 * E k q := by
  have hg := g.rise_good
  obtain ⟨E₁, hE₁, he₁⟩ := h.shift_eqMod (C.gap_good.add C.root_good)
  obtain ⟨E₂, hE₂, he₂⟩ := h.shift_eqMod ha
  let D := seedTaperTimeDir A.time
  let ρ := A.seedInnerShift d (seedTaperDir ((1, 0), 0) g.rise)
  let s := A.seedInnerShift d C.speed
  have hε := Good.eps A
  have hρ : A.Good ρ := h.shift_good hg.dirR
  have hs : A.Good s := h.shift_good C.speed_good
  let E₃ : K → Lift → ℝ := fun k q ↦ ∑ a, (2 * (A.seedInnerShift d (A.rot a g.rise) k q * (A.rot a d k q * ρ k q)) +
    A.eps (A.base k) ^ 2 * ((A.rot a d k q * ρ k q) * (A.rot a d k q * ρ k q)))
  have hE₃ : A.Good E₃ := Good.sum _ fun a _ ↦ by
    have h₁ := (h.good.rot a).mul hρ
    exact ((Good.const A 2).mul ((h.shift_good (hg.rot a)).mul h₁)).add ((Good.eps_pow A 2).mul (h₁.mul h₁))
  refine ⟨fun k q ↦ E₁ k q + A.eps (A.base k) * E₂ k q - seedTaperDir D d k q * s k q - 1 / 8 * E₃ k q,
    ((hE₁.add (hε.mul hE₂)).sub (h.good.dirT.mul hs)).sub ((Good.const A (1 / 8)).mul hE₃), fun k hk q hq ↦ ?_⟩
  have hεk := (A.eps_pos (A.base k)).ne'
  let Q := seedTaperGraphMap (A.seedInnerRadius d k) q
  have hQ : Q ∈ A.dom k := h.graph_mem hq
  have h₁ := hR k hk Q hQ
  have hT := h.time_shift hg.reg hq
  have hρs : ρ k q = -(1 + A.eps (A.base k) * s k q) := g.speed_eq k Q hQ
  have hsum : ∑ a, A.rot a (A.seedInnerShift d g.rise) k q ^ 2 =
      ∑ a, A.rot a g.rise k Q ^ 2 + A.eps (A.base k) ^ 2 * E₃ k q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [h.rot_shift hg.reg a hq]
    change (A.eps (A.base k) ^ 2 * A.rot a d k q * ρ k q + A.rot a g.rise k Q) ^ 2 = A.rot a g.rise k Q ^ 2 +
      A.eps (A.base k) ^ 2 * (2 * (A.rot a g.rise k Q * (A.rot a d k q * ρ k q)) +
        A.eps (A.base k) ^ 2 * ((A.rot a d k q * ρ k q) * (A.rot a d k q * ρ k q)))
    ring
  have he₁' : C.gap k Q + C.root k Q = C.gap k q + C.root k q + A.eps (A.base k) ^ 2 * E₁ k q := he₁ k q hq
  have he₂' : a₁ k Q = a₁ k q + A.eps (A.base k) ^ 2 * E₂ k q := he₂ k q hq
  rw [he₁', he₂'] at h₁
  have hT' : seedTaperDir D (A.seedInnerShift d g.rise) k q = A.eps (A.base k) ^ 2 * seedTaperDir D d k q * ρ k q +
      seedTaperDir D g.rise k Q := hT
  have h₂ : seedInnerDensity A (A.seedInnerShift d R) (A.seedInnerShift d g.rise) k q =
      seedInnerDensity A R g.rise k Q + A.eps (A.base k) * seedTaperDir D d k q * ρ k q -
        A.eps (A.base k) ^ 2 * (1 / 8 * E₃ k q) := by
    change (A.eps (A.base k) ^ 2)⁻¹ * ((R k Q)⁻¹ - (1 + A.eps (A.base k) ^ 2 * g.rise k Q) + A.eps (A.base k) *
      seedTaperDir D (A.seedInnerShift d g.rise) k q - A.eps (A.base k) ^ 2 / 4 * (1 / 2 *
        ∑ a, A.rot a (A.seedInnerShift d g.rise) k q ^ 2)) = (A.eps (A.base k) ^ 2)⁻¹ * ((R k Q)⁻¹ -
          (1 + A.eps (A.base k) ^ 2 * g.rise k Q) + A.eps (A.base k) * seedTaperDir D g.rise k Q -
            A.eps (A.base k) ^ 2 / 4 * (1 / 2 * ∑ a, A.rot a g.rise k Q ^ 2)) + _ - _
    rw [hT', hsum]
    field_simp
    ring
  rw [h₂, h₁, hρs]
  change _ = _ + _ * (_ - seedTaperDir D d k q) + _
  ring

end SeedTaperGraph

end NLW
