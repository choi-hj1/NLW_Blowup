module

public import NLW.Acoustic.OuterChartRefLower
public import NLW.Acoustic.OuterChartRefPerturb
import all NLW.Acoustic.OuterSlowCoefBall
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity of the time matrix over a general graph

Section 6.2, (6.7): at the reference the mixed entries of `ℳ` have order `ε³` and its first diagonal
entry is `2 - ε⁴ A` up to negligible errors, and the components of the transport in the spatial
directions are at most `6 K + 1` if the slopes are at most `K ε²`.
-/

public section

open Set Matrix
open scoped BigOperators

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground

/-- The time matrix over a general graph. -/
@[expose] noncomputable def outerChartRefMass (ε A : ℝ) (g : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
     0, A, 0, 0, 0, 0;
     0, 0, 2 - A * ε ^ 4, -(ε * g 0) / 2, -(ε * g 1) / 2, -(ε * g 2) / 2;
     0, 0, -(ε * g 0) / 2, 1, 0, 0;
     0, 0, -(ε * g 1) / 2, 0, 1, 0;
     0, 0, -(ε * g 2) / 2, 0, 0, 1]

theorem outerChartRefMass_eq (ε A : ℝ) (g : Fin 3 → ℝ) :
    finiteGraphPotentialMass A (outerChartRefModified ε A g) = outerChartRefMass ε A g := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The scalars which determine the matrices, read from a background. -/
@[expose] noncomputable def outerChartRefSlopeOf (b : Bg) : Fin 3 → ℝ :=
  outerChartRefSlope (Matrix.of b.1.1.2.2) b.1.1.2.1

@[expose] noncomputable def outerChartRefTimeOf (ε : ℝ) (b : Bg) : ℝ :=
  outerChartRefTime ε b.1.1.1.2 b.2.1.1.1 (Matrix.of b.1.1.2.2) b.1.1.2.1

@[expose] noncomputable def outerChartRefReactionOf (ε : ℝ) (b : Bg) : ℝ :=
  outerChartRefReaction ε b.1.1.1.1 (outerChartRefTimeOf ε b) b.1.2.1.2 (b.2.1.2 0 / b.2.1.1.1 ^ 2)
    (outerChartRefTrace b.1.1.1.2 b.2.1.1.1 b.1.2.2.1 0) (outerChartRefSlopeOf b) b.1.2.1.1

@[expose] noncomputable def outerChartRefResidualOf (L : ℝ) (b : Bg) : ℝ :=
  b.2.1.2 1 + (b.1.1.1.2 - 1 / b.2.1.1.1) * b.2.1.2 0 + (b.2.1.2 7 + b.2.1.2 9) / 2 + 2 * L

private theorem mass_quad (ε A : ℝ) (g : Fin 3 → ℝ) (z : Vec) :
    z ⬝ᵥ (outerChartRefMass ε A g *ᵥ z) = z 0 ^ 2 + A * z 1 ^ 2 + (2 - A * ε ^ 4) * z 2 ^ 2 +
      z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 - ε * z 2 * (g 0 * z 3 + g 1 * z 4 + g 2 * z 5) := by
  simp [outerChartRefMass, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Section 6.3, (6.9): the positivity of the time matrix and the principal bounds of
`OuterExactPointBounds` at a point whose coefficients are within `ε ^ 4` of those of a background
`b` at `α = 0`. The time coefficient of `b` is in `[s / 2, 4]`, with `ε ^ 2 ≤ s ≤ 2`, `ε ≤ 1 / 5`,
and the slopes of the graph are at most `K ε ^ 2`, `K ε ≤ 1 / 16`. The height speeds are at most
`4`. -/
theorem outerChartRef_mass_principal {ε α L s K : ℝ} {Ω : ℝ × ℝ} {b : Bg} {p : FiniteAcousticPoint}
    (hε : 0 < ε) (hε₅ : ε ≤ 1 / 5) (hs : ε ^ 2 ≤ s) (hs₂ : s ≤ 2) (hb : OuterChartRefGeometry b)
    (hA : s / 2 ≤ outerChartRefTimeOf ε b) (hA' : outerChartRefTimeOf ε b ≤ 4) (hK : 0 ≤ K)
    (hKε : K * ε ≤ 1 / 16) (hg : ∀ j, |outerChartRefSlopeOf b j| ≤ K * ε ^ 2) (hd : |p.speed| ≤ 4)
    (hd' : |b.1.1.1.1| ≤ 4)
    (h : ‖outerExactCoefficients .outgoing ε α L 0 0 Ω p -
      outerExactCoefficients .outgoing ε 0 L 0 0 Ω (b, 0)‖ ≤ ε ^ 4) :
    (∀ z : Vec, s / 8 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α L 0 0 p).1 *ᵥ z)) ∧
    FiniteAcousticOutgoingSlowPrincipalBounds .outgoing ε α L 0 (6 * K + 1) s p := by
  obtain ⟨h₁, h₂, -, -⟩ := outerChartRef_coefficients hε.ne' L Ω hb
  set A := outerChartRefTimeOf ε b
  set g := outerChartRefSlopeOf b
  change (outerExactCoefficients .outgoing ε 0 L 0 0 Ω (b, 0)).1 =
    finiteGraphPotentialMass A (outerChartRefModified ε A g) at h₁
  rw [outerChartRefMass_eq] at h₁
  change (outerExactCoefficients .outgoing ε 0 L 0 0 Ω (b, 0)).2.1 =
    finiteAcousticGeneratorFlux Ω (fun k ↦ finiteGraphPotentialPrincipal ε (ε ^ 4) A
      (b.1.1.1.1 / (2 * ε)) (outerChartRefTransport ε b.1.1.1.1 g) (outerChartRefModified ε A g) k) at h₂
  let C := finiteAcousticPointCoefficients .outgoing ε α L 0 0 p
  have hmass (i j : Fin 6) : |C.1 i j - outerChartRefMass ε A g i j| ≤ ε ^ 4 := by
    rw [← h₁]
    exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (C.1 - _) i)).trans ((norm_fst_le _).trans h)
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
  -- The mixed entries.
  have hsum (z : Vec) : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcross (z : Vec) : ε * z 2 * (g 0 * z 3 + g 1 * z 4 + g 2 * z 5) ≤ s / 8 * ∑ i, z i ^ 2 := by
    have h₃ : K * ε ^ 2 * ε ≤ s / 16 := by
      calc K * ε ^ 2 * ε = K * ε * ε ^ 2 := by ring
        _ ≤ 1 / 16 * s := mul_le_mul hKε hs (sq_nonneg _) (by norm_num)
        _ = s / 16 := by ring
    have h₄ (j : Fin 3) (y : ℝ) : ε * z 2 * (g j * y) ≤ s / 16 * ((z 2 ^ 2 + y ^ 2) / 2) := by
      have k₁ : ε * z 2 * (g j * y) ≤ |g j| * ε * (|z 2| * |y|) := by
        refine (le_abs_self _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε]
        ring
      have k₂ : |g j| * ε ≤ s / 16 := (mul_le_mul_of_nonneg_right (hg j) hε.le).trans h₃
      have k₃ : |z 2| * |y| ≤ (z 2 ^ 2 + y ^ 2) / 2 := by
        have := two_mul_le_add_sq |z 2| |y|
        rw [sq_abs, sq_abs] at this
        linarith only [this]
      exact k₁.trans (mul_le_mul k₂ k₃ (by positivity) (by linarith only [hs₀]))
    have h₅ := h₄ 0 (z 3)
    have h₆ := h₄ 1 (z 4)
    have h₇ := h₄ 2 (z 5)
    rw [Fin.sum_univ_six]
    have k (i : Fin 6) := mul_nonneg hs₀.le (sq_nonneg (z i))
    linarith only [h₅, h₆, h₇, k 0, k 1, k 2, k 3, k 4, k 5]
  have hlow (z : Vec) : s / 8 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z) := by
    have h₃ := quad_le (Q := fun i j ↦ outerChartRefMass ε A g i j) hmass z
    have h₄ : 3 / 8 * s * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (outerChartRefMass ε A g *ᵥ z) := by
      rw [mass_quad]
      have hc := hcross z
      rw [Fin.sum_univ_six] at hc ⊢
      have k (i : Fin 6) {d : ℝ} (hd : s / 2 ≤ d) := mul_le_mul_of_nonneg_right hd (sq_nonneg (z i))
      have h1 : s / 2 ≤ 1 := by linarith only [hs₂]
      linarith only [hc, k 0 h1, k 1 hA, k 2 (show s / 2 ≤ 2 - A * ε ^ 4 by linarith only [h1, hAε]),
        k 3 h1, k 4 h1, k 5 h1]
    have h₅ : ((6 : ℕ) : ℝ) * ε ^ 4 * ∑ i, z i ^ 2 ≤ s / 4 * ∑ i, z i ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (hsum z)
      push_cast
      linarith only [hε4, hs₀]
    have h₇ : -(((6 : ℕ) : ℝ) * ε ^ 4 * ∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of C.1 *ᵥ z) - z ⬝ᵥ (outerChartRefMass ε A g *ᵥ z) := (abs_le.mp h₃).1
    have h₈ : s / 8 * (∑ i, z i ^ 2) = 3 / 8 * s * (∑ i, z i ^ 2) - s / 4 * ∑ i, z i ^ 2 := by ring
    rw [h₈]
    exact (sub_le_sub h₄ h₅).trans (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp h₇))
  refine ⟨hlow, finiteAcousticOutgoingSlowPrincipalBounds_of_mass (δ := 0) (μ := s / 8) hε p hd
    (by linarith only [hs₀]) hlow ⟨?_, fun u => ?_, fun u => ?_⟩⟩
  · have h₃ := hmass 1 1
    rw [show outerChartRefMass ε A g 1 1 = A from rfl] at h₃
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
        (2 * K + ε ^ 4) * Real.sqrt (∑ i, u i ^ 2) := by
      let N : Mat := fun a c ↦ finiteGraphPotentialPrincipal ε (ε ^ 4) A (b.1.1.1.1 / (2 * ε))
          (outerChartRefTransport ε b.1.1.1.1 g) (outerChartRefModified ε A g) i.succ a c
      have h₃ : |C.2.1 i.succ 1 1 - N 1 1| ≤ ε ^ 4 := by
        have h₃ := (norm_fst_le _).trans ((norm_snd_le _).trans h)
        have h₄ := (norm_le_pi_norm _ (Sum.inr i)).trans h₃
        rw [Prod.snd_sub, Prod.fst_sub, h₂] at h₄
        exact ((norm_le_pi_norm _ 1).trans (norm_le_pi_norm (C.2.1 i.succ - N) 1)).trans h₄
      have h₄ : N 1 1 = -(b.1.1.1.1 * g i) / (2 * ε ^ 2) := by
        change -(b.1.1.1.1 * g i) / (2 * ε ^ 2) - A * ε ^ 4 * (b.1.1.1.1 / (2 * ε)) *
          finiteGraphE0 i.succ = _
        simp [finiteGraphE0]
      have h₅ : C.2.1 i.succ 1 1 = (acousticOuterPhysicalSignedPrincipal .outgoing ε p.speed α L
          p.height (finiteAcousticPointJet .outgoing ε 0 p) p.shear (Matrix.of p.frame)).2.1 i.succ := by
        refine (sub_eq_self (a := (acousticOuterPhysicalSignedPrincipal .outgoing ε p.speed α L
          p.height (finiteAcousticPointJet .outgoing ε 0 p) p.shear (Matrix.of p.frame)).2.1 i.succ)
            (b := _ * finiteGraphE0 i.succ)).mpr ?_
        simp [finiteGraphE0]
      have h₆ : |-(b.1.1.1.1 * g i) / (2 * ε ^ 2)| ≤ 2 * K := by
        rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * ε ^ 2),
          div_le_iff₀ (by positivity)]
        calc |b.1.1.1.1| * |g i| ≤ 4 * (K * ε ^ 2) := mul_le_mul hd' (hg i) (abs_nonneg _) (by norm_num)
          _ = _ := by ring
      rw [h₄, h₅] at h₃
      rw [abs_mul, mul_comm]
      refine mul_le_mul ?_ (Real.abs_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (u i))
        (Finset.mem_univ i))) (abs_nonneg _) (by positivity)
      have h₇ := abs_sub_abs_le_abs_sub ((acousticOuterPhysicalSignedPrincipal .outgoing ε p.speed α L
        p.height (finiteAcousticPointJet .outgoing ε 0 p) p.shear (Matrix.of p.frame)).2.1 i.succ)
          (-(b.1.1.1.1 * g i) / (2 * ε ^ 2))
      linarith only [h₃, h₆, h₇]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hT i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    push_cast
    linarith only [hε4, hs₂]

end NLW
