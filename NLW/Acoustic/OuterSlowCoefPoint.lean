module

public import NLW.Acoustic.OuterSlowJointBound
public import NLW.Acoustic.OuterExactReference
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds of the coefficients near a background

(6.9) (Section 6.3). The joint bounds of the outgoing coefficients at a background of size `ε ^
(-q)` and a difference of size a power of `ε`, with one power of `ε` absorbing all constants. The
velocity of the actual jet differs from that of the comparison by at most a multiple of `ε ^ (-q)`
times the difference.
-/

public section

open Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "Z" => FiniteAcousticPoint × (ℝ × ℝ × ℝ × ℝ × ℝ)

/-- The coefficients of the comparison system are the joint coefficients at fixed parameters. -/
theorem outerSlowJointCoefficients_eq (Ω : ℝ × ℝ) (ε α L : ℝ) (p : FiniteAcousticPoint) :
    outerSlowJointCoefficients Ω (p, (ε, α, L, 0, 0)) =
      outerExactCoefficients .outgoing ε α L 0 0 Ω p := rfl

/-- The velocity of the actual jet. -/
private theorem pointJet_fst {ε : ℝ} (hε : ε ≠ 0) {β : Bg} (hd : β.1.1.1.1 ≠ 0) (u : Vec) :
    (finiteAcousticPointJet .outgoing ε 0 (β, u)).1 =
      β.2.1.1.1 + β.2.2 * (u 1 - ε ^ 2 * u 2) := by
  let W : Fin 5 → ℝ := Fin.cases (FiniteGraphNormalization.outgoing.b ε β.1.1.1.1 *
    finiteGraphOrdinaryVelocity ε (FiniteGraphNormalization.outgoing.eta ε) (u 1)
      (fun i => u i.succ.succ)) (fun i => (finiteGraphWeight ε i)⁻¹ * u i.succ.succ)
  have hw : (acousticTrialPointFrame .outgoing ε (β, u) *ᵥ W) 0 =
      (-β.1.1.1.1)⁻¹ * (β.1.1.1.1 / (2 * ε) * (u 1 - ε ^ 4 * (ε ^ 2)⁻¹ * u 2)) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have h (i : Fin 4) : acousticTrialPointFrame .outgoing ε (β, u) 0 i.succ = 0 := rfl
    simp only [h, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  change β.2.1.1.1 + (FiniteGraphNormalization.outgoing.potentialVariationScale ε * β.2.2) *
    (2 * (acousticTrialPointFrame .outgoing ε (β, u) *ᵥ W) 0) = _
  rw [hw, FiniteGraphNormalization.potentialVariationScale]
  field_simp

/-- For every order `m` and every power `q` there are `K` and `ε₀` such that, for `ε < ε₀`,
`|a| ≤ ε ^ K`, `|L| ≤ 1`, a background `β` of size `4 ε ^ (-q)` with height speed at least `1 / 2` and
velocity at least `2 / 3`, and a difference `u` of size `ε ^ K`, the point is in the domain of
the coefficients, the coefficients are smooth there jointly in the parameters, and their
derivatives of order at most `m`, in the point or jointly, are at most `ε ^ (-K)`. -/
theorem exists_outerSlow_point_bounds (Ω : ℝ × ℝ) (m q : ℕ) :
    ∃ (K : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ ∀ {ε a L : ℝ} {β : Bg} {u : Vec}, 0 < ε → ε < ε₀ →
      |a| ≤ ε ^ K → |L| ≤ 1 → ‖β‖ ≤ 4 * (ε ^ q)⁻¹ → 1 / 2 ≤ β.1.1.1.1 → 2 / 3 ≤ β.2.1.1.1 →
      ‖u‖ ≤ ε ^ K →
      (β, u) ∈ finiteAcousticPointDomain .outgoing ε a L 0 ∧
      ContDiffAt ℝ ∞ (outerSlowJointCoefficients Ω) ((β, u), (ε, a, L, 0, 0)) ∧
      ∀ n ≤ m, ‖iteratedFDeriv ℝ n (outerSlowJointCoefficients Ω) ((β, u), (ε, a, L, 0, 0))‖ ≤
          (ε ^ K)⁻¹ ∧
        ‖iteratedFDeriv ℝ n (outerExactCoefficients .outgoing ε a L 0 0 Ω) (β, u)‖ ≤ (ε ^ K)⁻¹ := by
  obtain ⟨C, N₁, hC, hder⟩ := exists_norm_iteratedFDeriv_outerSlowJoint_le Ω m
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let K₁ := (q + 3) * N₁ + 1
  refine ⟨K₁ + (q + 6), min (1 / 2) (1 / C), by positivity, min_le_left _ _, ?_⟩
  intro ε a L β u hε hεm ha hL hβ hd hR hu
  have hε₂ : ε ≤ 1 / 2 := (hεm.trans_le (min_le_left _ _)).le
  have hε₁ : ε ≤ 1 := hε₂.trans (by norm_num)
  have hεC : ε * C ≤ 1 := (le_div_iff₀ hC₀).mp (hεm.trans_le (min_le_right _ _)).le
  have hinv : 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ zero_lt_two hε]
    simpa using hε₂
  have h1 : 1 ≤ (ε ^ q)⁻¹ := one_le_inv_iff₀.mpr ⟨pow_pos hε q, pow_le_one₀ hε.le hε₁⟩
  have hPq : 8 * (ε ^ q)⁻¹ ≤ (ε ^ (q + 3))⁻¹ := by
    rw [pow_add, mul_inv, mul_comm 8, ← inv_pow ε 3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ zero_le_two hinv 3
  have hPi : ε⁻¹ ≤ (ε ^ (q + 3))⁻¹ := inv_anti₀ (pow_pos hε _)
    ((pow_le_pow_of_le_one hε.le hε₁ (Nat.succ_le_of_lt (by omega : 0 < q + 3))).trans_eq (pow_one ε))
  set P := (ε ^ (q + 3))⁻¹ with hP
  have hP₂ : 2 ≤ P := hinv.trans hPi
  have hP₀ : 0 ≤ P := zero_le_two.trans hP₂
  have hP₁ : 1 ≤ P := one_le_two.trans hP₂
  have hCP : C * P ^ N₁ ≤ (ε ^ K₁)⁻¹ := by
    rw [hP, inv_pow, ← pow_mul, show K₁ = (q + 3) * N₁ + 1 from rfl, pow_succ, mul_inv, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [le_inv_comm₀ hC₀ hε, ← one_div, le_div_iff₀ hC₀]
  have hK : (ε ^ K₁)⁻¹ ≤ (ε ^ (K₁ + (q + 6)))⁻¹ := inv_anti₀ (pow_pos hε _)
    (pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_right _ _))
  have ha₁ : |a| ≤ 1 := ha.trans (pow_le_one₀ hε.le hε₁)
  have hu₁ : ‖u‖ ≤ 1 := hu.trans (pow_le_one₀ hε.le hε₁)
  have hε' : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  have hjet : 1 / 2 ≤ (finiteAcousticPointJet .outgoing ε 0 (β, u)).1 := by
    have hd₀ : β.1.1.1.1 ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hd).ne'
    have hb : |β.2.2| ≤ 4 * (ε ^ q)⁻¹ := ((norm_snd_le β.2).trans (norm_snd_le β)).trans hβ
    have hu' : |u 1 - ε ^ 2 * u 2| ≤ 2 * ε ^ (q + 6) := by
      have h₁ : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
      have h₂ : |ε ^ 2 * u 2| ≤ ‖u‖ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hε.le hε₁)).trans
          (norm_le_pi_norm u 2)
      have h₃ : ‖u‖ ≤ ε ^ (q + 6) :=
        hu.trans (pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_left _ _))
      have := abs_sub (u 1) (ε ^ 2 * u 2)
      linarith only [this, h₁, h₂, h₃]
    have h₆ : ε ^ 6 ≤ 1 / 64 := (pow_le_pow_left₀ hε.le hε₂ 6).trans (by norm_num)
    have hprod : |β.2.2 * (u 1 - ε ^ 2 * u 2)| ≤ 1 / 8 := by
      rw [abs_mul]
      calc _ ≤ 4 * (ε ^ q)⁻¹ * (2 * ε ^ (q + 6)) := mul_le_mul hb hu' (abs_nonneg _) (by positivity)
        _ = 8 * ε ^ 6 := by
          rw [pow_add]
          field_simp
          ring
        _ ≤ 1 / 8 := by linarith only [h₆]
    rw [pointJet_fst hε.ne' hd₀]
    linarith only [hR, (abs_le.mp hprod).1]
  let z : Z := ((β, u), (ε, a, L, 0, 0))
  have hz : ‖z‖ ≤ P := by
    refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, hu₁.trans hP₁⟩,
      norm_prod_le_iff.mpr ⟨hε'.trans hP₁, norm_prod_le_iff.mpr ⟨ha₁.trans hP₁,
        norm_prod_le_iff.mpr ⟨hL.trans hP₁, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩⟩⟩
    · exact hβ.trans (by linarith only [hPq, h1])
    all_goals exact norm_zero.le.trans hP₀
  have hzε : |z.2.1⁻¹| ≤ P := by
    change |ε⁻¹| ≤ _
    rwa [abs_of_pos (inv_pos.mpr hε)]
  have hzα : |z.2.2.1| ≤ (C * P ^ N₁)⁻¹ := by
    change |a| ≤ _
    refine ha.trans ((pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_right K₁ _)).trans ?_)
    rw [le_inv_comm₀ (pow_pos hε _) (by positivity)]
    exact hCP
  obtain ⟨h₁, h₂, h₃⟩ := hder (z := z) hε.ne' hd hP₂ hz hzε hzα (hR.trans' (by norm_num)) hjet
  exact ⟨h₁, h₂, fun n hn => ⟨((h₃ n hn).1.trans hCP).trans hK, ((h₃ n hn).2.trans hCP).trans hK⟩⟩

end NLW
