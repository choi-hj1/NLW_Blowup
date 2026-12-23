module

public import NLW.Acoustic.OuterSlowCoefPoint
public import NLW.Acoustic.OuterSlowCoefEntry
public import NLW.Acoustic.OuterExactPoint
public import NLW.Acoustic.BaseFamilyOuterPrincipal
import all NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.FiniteNonlinearGalerkin
import NLW.Acoustic.BaseFamilyOuterPrefixComposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients in a small ball about an almost flat background

(6.9) (Section 6.3) on the slow disks: the fields of `OuterExactPointBounds` which are asked for all
small changes of the comparison and all small differences. The coefficients there are within `ε ^ 4`
of the explicit ones over the flat graph. The time matrix of the latter is diagonal, `(1, A, 2 - A ε
^ 4, 1, 1, 1)`.
-/

public section

open Set
open scoped BigOperators ContDiff Matrix Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "TwoJet" => AcousticOuterFirstJet × AcousticOuterSecondJet
local notation "Z" => FiniteAcousticPoint × (ℝ × ℝ × ℝ × ℝ × ℝ)

/-- For every power `q` and order `m` there is `K` such that, at `ε < ε₀`, `|α| ≤ ε ^ (K + 5)`,
`|L| ≤ 1`, and a background `β` of size `ε ^ (-q)` with height speed at least `1 / 2`, velocity at
least `3 / 4`, and within `ε ^ (K + 5)` of its flat part, all changes `v` of the comparison and all
differences `u` of size `ε ^ (K + 5)` stay in the domain of the coefficients. The derivatives
through order `m` are at most `ε ^ (-K)` there, and the coefficients are within `ε ^ 4` of those of
the flat part at `α = 0`. -/
theorem exists_outerSlow_ball (Ω : ℝ × ℝ) (m q : ℕ) :
    ∃ (K : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ ∀ {ε α L : ℝ} {β : Bg}, 0 < ε → ε < ε₀ →
      |α| ≤ ε ^ (K + 5) → |L| ≤ 1 → ‖β‖ ≤ (ε ^ q)⁻¹ → 1 / 2 ≤ β.1.1.1.1 → 3 / 4 ≤ β.2.1.1.1 →
      ‖β - outerSlowFlatten β‖ ≤ ε ^ (K + 5) → ∀ (v : TwoJet) (u : Vec), ‖v‖ ≤ ε ^ (K + 5) →
      ‖u‖ ≤ ε ^ (K + 5) →
      (β + outerExactShift v, u) ∈ finiteAcousticPointDomain .outgoing ε α L 0 ∧
      (∀ n ≤ m, ‖iteratedFDeriv ℝ n (outerExactCoefficients .outgoing ε α L 0 0 Ω)
        (β + outerExactShift v, u)‖ ≤ (ε ^ K)⁻¹) ∧
      ‖outerExactCoefficients .outgoing ε α L 0 0 Ω (β + outerExactShift v, u) -
        outerExactCoefficients .outgoing ε 0 L 0 0 Ω (outerSlowFlatten β, 0)‖ ≤ ε ^ 4 := by
  obtain ⟨K, ε₁, hε₁₀, hε₁₂, hpt⟩ := exists_outerSlow_point_bounds Ω (m + 1) q
  refine ⟨K, min ε₁ (1 / 4), lt_min hε₁₀ (by norm_num), min_le_right _ _, ?_⟩
  intro ε α L β hε hεm hα hL hβ hd hR hnear v u hv hu
  have hεm₁ := hεm.trans_le (min_le_left _ _)
  have hε₄ : ε ≤ 1 / 4 := (hεm.trans_le (min_le_right _ _)).le
  have hε₁ : ε ≤ 1 := hε₄.trans (by norm_num)
  have hq1 : 1 ≤ (ε ^ q)⁻¹ := one_le_inv_iff₀.mpr ⟨pow_pos hε q, pow_le_one₀ hε.le hε₁⟩
  have hK5 : ε ^ (K + 5) ≤ ε ^ K := pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_right _ _)
  have h5 : ε ^ (K + 5) ≤ 1 / 16 := by
    refine (pow_le_pow_of_le_one hε.le hε₁ (by omega : 2 ≤ K + 5)).trans ?_
    exact (pow_le_pow_left₀ hε.le hε₄ 2).trans (by norm_num)
  let β' := β + outerExactShift v
  let z₁ : Z := ((β', u), (ε, α, L, 0, 0))
  let z₀ : Z := ((outerSlowFlatten β, 0), (ε, 0, L, 0, 0))
  have hfl : ‖outerSlowFlatten β‖ ≤ 2 * (ε ^ q)⁻¹ := by
    have h := norm_outerSlowFlatWord_le (fun _ => β) []
    rw [outerSlowFlatWord_nil] at h
    exact h.trans (by linarith only [hβ, hq1])
  have hβ' : ‖β'‖ ≤ 2 * (ε ^ q)⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_outerExactShift_apply]
    linarith only [hβ, hv, h5, hq1]
  have hRv : 2 / 3 ≤ β'.2.1.1.1 := by
    have h : |v.1.1| ≤ ‖v‖ := (norm_fst_le v.1).trans (norm_fst_le v)
    change 2 / 3 ≤ β.2.1.1.1 + v.1.1
    linarith only [hR, (abs_le.mp h).1, hv, h5]
  have hd' : β'.1.1.1.1 = β.1.1.1.1 := add_zero _
  have hflat : (outerSlowFlatten β).1.1.1.1 = 1 ∧ (outerSlowFlatten β).2 = β.2 :=
    ⟨zero_add _, outerSlowFlatten_snd _⟩
  have hseg {z : Z} (hz : z ∈ segment ℝ z₀ z₁) :
      ContDiffAt ℝ ∞ (outerSlowJointCoefficients Ω) z ∧
        ‖iteratedFDeriv ℝ 1 (outerSlowJointCoefficients Ω) z‖ ≤ (ε ^ K)⁻¹ := by
    obtain ⟨θ₁, θ₂, k₁, k₂, k₁₂, rfl⟩ := hz
    have k₂₁ : θ₂ ≤ 1 := by linarith only [k₁, k₁₂]
    have k₁₁ : θ₁ ≤ 1 := by linarith only [k₂, k₁₂]
    let γ := θ₁ • outerSlowFlatten β + θ₂ • β'
    have he : θ₁ • z₀ + θ₂ • z₁ = ((γ, θ₂ • u), (ε, θ₂ * α, L, 0, 0)) := by
      have h₃ (r : ℝ) : θ₁ * r + θ₂ * r = r := by rw [← add_mul, k₁₂, one_mul]
      refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (h₃ ε) (Prod.ext ?_ (Prod.ext (h₃ L)
        (Prod.ext (h₃ 0) (h₃ 0)))))
      · change θ₁ • (0 : Vec) + θ₂ • u = _
        rw [smul_zero, zero_add]
      · change θ₁ * 0 + θ₂ * α = θ₂ * α
        rw [mul_zero, zero_add]
    have hγ : ‖γ‖ ≤ 4 * (ε ^ q)⁻¹ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg k₁, Real.norm_of_nonneg k₂]
      have h₁ := mul_le_mul k₁₁ hfl (norm_nonneg _) zero_le_one
      have h₂ := mul_le_mul k₂₁ hβ' (norm_nonneg _) zero_le_one
      linarith only [h₁, h₂]
    have hsα : |θ₂ * α| ≤ ε ^ K := by
      rw [abs_mul, abs_of_nonneg k₂]
      exact (mul_le_of_le_one_left (abs_nonneg _) k₂₁).trans (hα.trans hK5)
    have hsu : ‖θ₂ • u‖ ≤ ε ^ K := by
      rw [norm_smul, Real.norm_of_nonneg k₂]
      exact (mul_le_of_le_one_left (norm_nonneg _) k₂₁).trans (hu.trans hK5)
    have hdγ : 1 / 2 ≤ γ.1.1.1.1 := by
      change 1 / 2 ≤ θ₁ * (outerSlowFlatten β).1.1.1.1 + θ₂ * β'.1.1.1.1
      rw [hflat.1, hd']
      have := mul_le_mul_of_nonneg_left hd k₂
      linarith only [this, k₁, k₁₂]
    have hRγ : 2 / 3 ≤ γ.2.1.1.1 := by
      change 2 / 3 ≤ θ₁ * (outerSlowFlatten β).2.1.1.1 + θ₂ * β'.2.1.1.1
      rw [hflat.2]
      have h₁ := mul_le_mul_of_nonneg_left hR k₁
      have h₂ := mul_le_mul_of_nonneg_left hRv k₂
      linarith only [h₁, h₂, k₁₂, k₁]
    rw [he]
    obtain ⟨-, h₂, h₃⟩ := hpt hε hεm₁ hsα hL hγ hdγ hRγ hsu
    exact ⟨h₂, (h₃ 1 (by omega)).1⟩
  obtain ⟨h₁, -, h₃⟩ := hpt hε hεm₁ (hα.trans hK5) hL (hβ'.trans (by linarith only [hq1]))
    (hd'.symm ▸ hd) hRv (hu.trans hK5)
  refine ⟨h₁, fun n hn => (h₃ n (by omega)).2, ?_⟩
  have hdist : ‖z₁ - z₀‖ ≤ 2 * ε ^ (K + 5) := by
    have hp : 0 ≤ 2 * ε ^ (K + 5) := by positivity
    have hp' : ε ^ (K + 5) ≤ 2 * ε ^ (K + 5) := by linarith only [hp]
    refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, ?_⟩, norm_prod_le_iff.mpr ⟨?_,
      norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩⟩⟩
    · change ‖β + outerExactShift v - outerSlowFlatten β‖ ≤ _
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_outerExactShift_apply]
      linarith only [hnear, hv]
    · change ‖u - 0‖ ≤ _
      rw [sub_zero]
      exact hu.trans hp'
    · change ‖ε - ε‖ ≤ _
      rwa [sub_self, norm_zero]
    · change ‖α - 0‖ ≤ _
      rw [sub_zero]
      exact hα.trans hp'
    · change ‖L - L‖ ≤ _
      rwa [sub_self, norm_zero]
    all_goals
      change ‖(0 : ℝ) - 0‖ ≤ _
      rwa [sub_self, norm_zero]
  have hmain := norm_iteratedFDeriv_sub_le_of_segment (f := outerSlowJointCoefficients Ω) 0
    (fun z hz => (hseg hz).1) (fun z hz => (hseg hz).2)
  have he : ‖outerSlowJointCoefficients Ω z₁ - outerSlowJointCoefficients Ω z₀‖ ≤
      (ε ^ K)⁻¹ * ‖z₁ - z₀‖ := by
    refine le_trans (le_of_eq ?_) hmain
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  refine (he.trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans ?_
  calc (ε ^ K)⁻¹ * (2 * ε ^ (K + 5)) = (2 * ε) * ε ^ 4 := by
        rw [pow_add]
        field_simp
    _ ≤ 1 * ε ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [hε₄]) (by positivity)
    _ = _ := one_mul _

private theorem quad_le {n : ℕ} {R Q : Fin n → Fin n → ℝ} {δ : ℝ} (hRQ : ∀ i j, |R i j - Q i j| ≤ δ)
    (z : Fin n → ℝ) : |z ⬝ᵥ (Matrix.of R *ᵥ z) - z ⬝ᵥ (Matrix.of Q *ᵥ z)| ≤
      n * δ * ∑ i, z i ^ 2 := by
  have h₁ : z ⬝ᵥ (Matrix.of R *ᵥ z) - z ⬝ᵥ (Matrix.of Q *ᵥ z) =
      ∑ i, ∑ j, z i * ((R i j - Q i j) * z j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h₁]
  have h₂ (i j : Fin n) : |z i * ((R i j - Q i j) * z j)| ≤ δ * ((z i ^ 2 + z j ^ 2) / 2) := by
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hRQ i j)
    rw [abs_mul, abs_mul, mul_left_comm]
    refine mul_le_mul (hRQ i j) ?_ (by positivity) hδ
    have := two_mul_le_add_sq |z i| |z j|
    rw [sq_abs, sq_abs] at this
    linarith only [this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h₂ i j)).trans_eq ?_)
  simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The positivity of the time matrix and the principal bounds of `OuterExactPointBounds` at a point
whose coefficients are within `ε ^ 4` of those of a flat background `b` at `α = 0`. The time entry `A` of
`b` satisfies `s / 2 ≤ A ≤ 4`, with `ε ^ 2 ≤ s ≤ 2`, `ε ≤ 1 / 5`, and the height speed at the point is
at most `4`. The lower bound of the time matrix is `s / 4`, and the constant of the transport is `1`. -/
theorem outerSlow_mass_principal {ε α L s : ℝ} {Ω : ℝ × ℝ} {b : Bg} {p : FiniteAcousticPoint}
    (hε : 0 < ε) (hε₅ : ε ≤ 1 / 5) (hs : ε ^ 2 ≤ s) (hs₂ : s ≤ 2) (hb : OuterSlowFrame b)
    (hR : b.2.1.1.1 ≠ 0) (hA : s / 2 ≤ outerSlowTimeEntry b) (hA' : outerSlowTimeEntry b ≤ 4)
    (hd : |p.speed| ≤ 4)
    (h : ‖outerExactCoefficients .outgoing ε α L 0 0 Ω p -
      outerExactCoefficients .outgoing ε 0 L 0 0 Ω (outerSlowFlatten b, 0)‖ ≤ ε ^ 4) :
    (∀ z : Vec, s / 4 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α L 0 0 p).1 *ᵥ z)) ∧
    FiniteAcousticOutgoingSlowPrincipalBounds .outgoing ε α L 0 1 s p := by
  have hR' : (outerSlowFlatten b).2.1.1.1 ≠ 0 := by
    rw [outerSlowFlatten_snd]
    exact hR
  obtain ⟨h₁, h₂, -, -⟩ := outerSlow_coefficients_flat hε.ne' L Ω (outerSlowFlatGeometry_flatten hb) hR'
  simp only [outerSlowFlatten_snd, outerSlowFlatten_height] at h₁ h₂
  change (outerExactCoefficients .outgoing ε 0 L 0 0 Ω (outerSlowFlatten b, 0)).1 =
    outerSlowMassMatrix ε (outerSlowTimeEntry b) at h₁
  change (outerExactCoefficients .outgoing ε 0 L 0 0 Ω (outerSlowFlatten b, 0)).2.1 =
    finiteAcousticGeneratorFlux Ω (outerSlowFluxMatrix ε (outerSlowTimeEntry b)) at h₂
  set A := outerSlowTimeEntry b
  let C := finiteAcousticPointCoefficients .outgoing ε α L 0 0 p
  have hmass (i j : Fin 6) : |C.1 i j - outerSlowMassMatrix ε A i j| ≤ ε ^ 4 := by
    rw [← h₁]
    exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (C.1 - _) i)).trans ((norm_fst_le _).trans h)
  have hflux (k : Fin 3) (i j : Fin 6) :
      |C.2.1 k.succ i j - outerSlowFluxMatrix ε A k.succ i j| ≤ ε ^ 4 := by
    have h₃ := (norm_fst_le _).trans ((norm_snd_le _).trans h)
    have h₄ := (norm_le_pi_norm _ (Sum.inr k)).trans h₃
    rw [Prod.snd_sub, Prod.fst_sub, h₂] at h₄
    exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (C.2.1 k.succ -
      outerSlowFluxMatrix ε A k.succ) i)).trans h₄
  have hε4 : ε ^ 4 ≤ s / 25 := by
    have h₃ : ε ^ 2 ≤ 1 / 25 := (pow_le_pow_left₀ hε.le hε₅ 2).trans (by norm_num)
    calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
      _ ≤ 1 / 25 * s := mul_le_mul h₃ hs (sq_nonneg ε) (by norm_num)
      _ = _ := by ring
  have hε4₀ : 0 ≤ ε ^ 4 := by positivity
  have hs₀ : 0 < s := (sq_pos_of_pos hε).trans_le hs
  have hAε : A * ε ^ 4 ≤ 1 := by
    have : A * ε ^ 4 ≤ 4 * (s / 25) := mul_le_mul hA' hε4 hε4₀ (by norm_num)
    linarith only [this, hs₂]
  have hlow (z : Vec) : s / 4 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z) := by
    have h₃ := quad_le hmass z
    have h₄ : s / 2 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (outerSlowMassMatrix ε A) *ᵥ z) := by
      have h₅ : z ⬝ᵥ (Matrix.of (outerSlowMassMatrix ε A) *ᵥ z) =
          z 0 ^ 2 + A * z 1 ^ 2 + (2 - A * ε ^ 4) * z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 := by
        change z ⬝ᵥ (Matrix.diagonal ![1, A, 2 - A * ε ^ 4, 1, 1, 1] *ᵥ z) = _
        simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_six, Matrix.cons_val]
        ring
      rw [h₅, Fin.sum_univ_six]
      have k (i : Fin 6) {d : ℝ} (hd : s / 2 ≤ d) := mul_le_mul_of_nonneg_right hd (sq_nonneg (z i))
      have h1 : s / 2 ≤ 1 := by linarith only [hs₂]
      linarith only [k 0 h1, k 1 hA, k 2 (show s / 2 ≤ 2 - A * ε ^ 4 by linarith only [h1, hAε]),
        k 3 h1, k 4 h1, k 5 h1]
    have hsum : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h₅ : ((6 : ℕ) : ℝ) * ε ^ 4 * ∑ i, z i ^ 2 ≤ s / 4 * ∑ i, z i ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hsum
      push_cast
      linarith only [hε4, hs₀]
    calc s / 4 * ∑ i, z i ^ 2 = s / 2 * (∑ i, z i ^ 2) - s / 4 * ∑ i, z i ^ 2 := by ring
      _ ≤ z ⬝ᵥ (Matrix.of (outerSlowMassMatrix ε A) *ᵥ z) - ((6 : ℕ) : ℝ) * ε ^ 4 * ∑ i, z i ^ 2 :=
        sub_le_sub h₄ h₅
      _ ≤ _ := by linarith only [(abs_le.mp h₃).1]
  refine ⟨hlow, finiteAcousticOutgoingSlowPrincipalBounds_of_mass (δ := 0) (μ := s / 4) hε p hd
    (by linarith only [hs₀]) hlow ⟨?_, fun u => ?_, fun u => ?_⟩⟩
  · have h₃ := hmass 1 1
    rw [show outerSlowMassMatrix ε A 1 1 = A from rfl] at h₃
    change s / 3 ≤ C.1 1 1
    linarith only [(abs_le.mp h₃).1, hA, hε4, hs₀]
  · let Q : Fin 3 → Fin 3 → ℝ := fun i j => C.1 i.succ.succ.succ j.succ.succ.succ
    have h₃ := quad_le (R := Q) (Q := fun i j => if i = j then 1 else 0) (δ := ε ^ 4) (fun i j => by
      have := hmass i.succ.succ.succ j.succ.succ.succ
      convert this using 3
      fin_cases i <;> fin_cases j <;> rfl) u
    have h₄ : u ⬝ᵥ (Matrix.of (fun i j : Fin 3 => if i = j then (1 : ℝ) else 0) *ᵥ u) =
        ∑ i, u i ^ 2 := by
      simp [Matrix.mulVec, dotProduct, pow_two]
    have hsum : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h₅ : ((3 : ℕ) : ℝ) * ε ^ 4 * ∑ i, u i ^ 2 ≤ 1 * ∑ i, u i ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hsum
      push_cast
      linarith only [hε4, hs₂]
    rw [h₄] at h₃
    refine le_trans (le_of_eq ?_) (show u ⬝ᵥ (Matrix.of Q *ᵥ u) ≤ _ by
      linarith only [(abs_le.mp h₃).2, h₅, hsum])
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), Fin.cases_zero, Fin.cases_succ,
      zero_mul, mul_zero, zero_add]
    rfl
  · have hT (i : Fin 3) : |u i * (acousticOuterPhysicalSignedPrincipal .outgoing ε p.speed α L p.height
        (finiteAcousticPointJet .outgoing ε 0 p) p.shear (Matrix.of p.frame)).2.1 i.succ| ≤
        ε ^ 4 * Real.sqrt (∑ i, u i ^ 2) := by
      have h₃ := hflux i 1 1
      have h₄ : outerSlowFluxMatrix ε A i.succ 1 1 = 0 := by fin_cases i <;> rfl
      have h₅ : C.2.1 i.succ 1 1 = (acousticOuterPhysicalSignedPrincipal .outgoing ε p.speed α L
          p.height (finiteAcousticPointJet .outgoing ε 0 p) p.shear (Matrix.of p.frame)).2.1 i.succ := by
        refine (sub_eq_self (a := (acousticOuterPhysicalSignedPrincipal .outgoing ε p.speed α L
          p.height (finiteAcousticPointJet .outgoing ε 0 p) p.shear (Matrix.of p.frame)).2.1 i.succ)
            (b := _ * finiteGraphE0 i.succ)).mpr ?_
        simp [finiteGraphE0]
      rw [h₄, sub_zero, h₅] at h₃
      rw [abs_mul, mul_comm]
      refine mul_le_mul h₃ ?_ (abs_nonneg _) hε4₀
      exact Real.abs_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ i))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hT i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    push_cast
    linarith only [hε4, hs₂]

end NLW
