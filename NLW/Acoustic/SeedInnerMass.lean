module

public import NLW.Acoustic.SeedInnerSize
public import NLW.Acoustic.OuterChartRefMass
import all NLW.Acoustic.SeedInnerMap
import all NLW.Acoustic.OuterSlowCoefBall
import all NLW.Acoustic.FiniteNonlinearGalerkin
import NLW.Acoustic.SeedBufferedPatchBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity of the time matrix in the transition

Proposition 4.3, and Sections 6.2 and 6.3: the time coefficient of the transition in the parameter
`r = s / ε²` is that of the outgoing system divided by `ε²`. If it is at least `2 μ`, the time
matrix is at least `μ` and the principal bounds of the comparison hold, under the hypotheses of
`seedInner_mass_principal`. -/

public section

open Set Matrix
open scoped BigOperators

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground

/-- The time matrix of the transition over a general graph at `α = 0`. -/
@[expose] noncomputable def seedInnerMass (ε A : ℝ) (g : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
     0, (ε ^ 2)⁻¹ * A, 0, 0, 0, 0;
     0, 0, 2 - A * ε ^ 4, -(ε * g 0) / 2, -(ε * g 1) / 2, -(ε * g 2) / 2;
     0, 0, -(ε * g 0) / 2, 1, 0, 0;
     0, 0, -(ε * g 1) / 2, 0, 1, 0;
     0, 0, -(ε * g 2) / 2, 0, 0, 1]

theorem seedInnerEntry_mul_mass (ε A : ℝ) (g : Fin 3 → ℝ) (i j : Fin 6) :
    seedInnerEntry ε i j * outerChartRefMass ε A g i j = seedInnerMass ε A g i j := by
  by_cases h : i = 1 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · rw [seedInnerEntry, ite_eq_right h, one_mul]
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h

private theorem seedInnerMass_quad (ε A : ℝ) (g : Fin 3 → ℝ) (z : Vec) :
    z ⬝ᵥ (seedInnerMass ε A g *ᵥ z) = z 0 ^ 2 + (ε ^ 2)⁻¹ * A * z 1 ^ 2 + (2 - A * ε ^ 4) * z 2 ^ 2 +
      z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 - ε * z 2 * (g 0 * z 3 + g 1 * z 4 + g 2 * z 5) := by
  simp [seedInnerMass, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The lower bound of the time matrix at `α = 0`. -/
private theorem seedInnerMass_lower {ε A μ K : ℝ} {g : Fin 3 → ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hμ : 0 < μ)
    (hμ₁ : μ ≤ 1 / 4) (hA : 2 * μ ≤ (ε ^ 2)⁻¹ * A) (hA' : (ε ^ 2)⁻¹ * A ≤ K) (hK : 0 ≤ K)
    (hKε : K * ε ≤ μ / 16) (hg : ∀ j, |g j| ≤ K * ε ^ 2) (z : Vec) :
    7 / 4 * μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (seedInnerMass ε A g *ᵥ z) := by
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hAε : A * ε ^ 4 ≤ 1 := by
    have h₁ : A ≤ K * ε ^ 2 := by
      have := mul_le_mul_of_nonneg_right hA' hε2.le
      rwa [mul_right_comm, inv_mul_cancel₀ hε2.ne', one_mul] at this
    calc A * ε ^ 4 ≤ K * ε ^ 2 * ε ^ 4 := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = K * ε * ε ^ 5 := by ring
      _ ≤ K * ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε₁) (by positivity)
      _ ≤ 1 := by linarith only [hKε, hμ₁]
  have h₄ (j : Fin 3) (y : ℝ) : ε * z 2 * (g j * y) ≤ μ / 16 * ((z 2 ^ 2 + y ^ 2) / 2) := by
    have k₁ : ε * z 2 * (g j * y) ≤ |g j| * ε * (|z 2| * |y|) := by
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε]
      ring
    have k₂ : |g j| * ε ≤ μ / 16 := by
      refine (mul_le_mul_of_nonneg_right (hg j) hε.le).trans (le_trans (le_of_eq ?_) (le_trans
        (mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε₁ : ε ^ 2 ≤ 1) (by positivity : 0 ≤ K * ε)) ?_))
      · ring
      · rwa [mul_one]
    have k₃ : |z 2| * |y| ≤ (z 2 ^ 2 + y ^ 2) / 2 := by
      have := two_mul_le_add_sq |z 2| |y|
      rw [sq_abs, sq_abs] at this
      linarith only [this]
    exact k₁.trans (mul_le_mul k₂ k₃ (by positivity) (by positivity))
  have h₅ := h₄ 0 (z 3)
  have h₆ := h₄ 1 (z 4)
  have h₇ := h₄ 2 (z 5)
  rw [seedInnerMass_quad, Fin.sum_univ_six]
  have k (i : Fin 6) {d : ℝ} (hd : 2 * μ ≤ d) := mul_le_mul_of_nonneg_right hd (sq_nonneg (z i))
  have k' (i : Fin 6) := mul_nonneg hμ.le (sq_nonneg (z i))
  have h1 : 2 * μ ≤ 1 := by linarith only [hμ₁]
  linarith only [h₅, h₆, h₇, k 0 h1, k 1 hA, k 2 (show 2 * μ ≤ 2 - A * ε ^ 4 by linarith only [h1, hAε]),
    k 3 h1, k 4 h1, k 5 h1, k' 0, k' 1, k' 2, k' 3, k' 4, k' 5]

/-- Proposition 4.3, and Sections 6.2 and 6.3: the positivity of the time matrix of the transition
and the principal bounds of `OuterExactPointBounds .transition` at a point `p`. The coefficients of
the outgoing system at the corresponding point are within `ε ^ 4` of those of a background `b` at `α
= 0` and zero difference. The time coefficient of `b` divided by `ε²` is in `[2 μ, K]`, with `0 < μ
≤ 1 / 4`, and the slopes of the graph are at most `K ε²`. Further `12 ε ≤ μ`, `K ε ≤ μ / 16`, and
the two height speeds are at most `4`. -/
theorem seedInner_mass_principal {ε α L μ K : ℝ} {Ω : ℝ × ℝ} {b : Bg} {p : FiniteAcousticPoint}
    (hε : 0 < ε) (hμ : 0 < μ) (hμ₁ : μ ≤ 1 / 4) (hεμ : 12 * ε ≤ μ) (hb : OuterChartRefGeometry b)
    (hA : 2 * μ ≤ (ε ^ 2)⁻¹ * outerChartRefTimeOf ε b) (hA' : (ε ^ 2)⁻¹ * outerChartRefTimeOf ε b ≤ K)
    (hK : 0 ≤ K) (hKε : K * ε ≤ μ / 16) (hg : ∀ j, |outerChartRefSlopeOf b j| ≤ K * ε ^ 2)
    (hd : |p.speed| ≤ 4) (hd' : |b.1.1.1.1| ≤ 4)
    (h : ‖outerExactCoefficients .outgoing ε α L 0 0 Ω (seedInnerPointEquiv hε.ne' p) -
      outerExactCoefficients .outgoing ε 0 L 0 0 Ω (b, 0)‖ ≤ ε ^ 4) :
    (∀ z : Vec, μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .transition ε α L 0 0 p).1 *ᵥ z)) ∧
    FiniteAcousticOutgoingSlowPrincipalBounds .transition ε α L 0 (6 * K + 1) μ p := by
  have hε₁ : ε ≤ 1 := by linarith only [hεμ, hμ₁]
  obtain ⟨h₁, h₂, -, -⟩ := outerChartRef_coefficients hε.ne' L Ω hb
  set A := outerChartRefTimeOf ε b
  set g := outerChartRefSlopeOf b
  change (outerExactCoefficients .outgoing ε 0 L 0 0 Ω (b, 0)).1 =
    finiteGraphPotentialMass A (outerChartRefModified ε A g) at h₁
  rw [outerChartRefMass_eq] at h₁
  change (outerExactCoefficients .outgoing ε 0 L 0 0 Ω (b, 0)).2.1 =
    finiteAcousticGeneratorFlux Ω (fun k ↦ finiteGraphPotentialPrincipal ε (ε ^ 4) A
      (b.1.1.1.1 / (2 * ε)) (outerChartRefTransport ε b.1.1.1.1 g) (outerChartRefModified ε A g) k) at h₂
  let C := finiteAcousticPointCoefficients .outgoing ε α L 0 0 (seedInnerPointEquiv hε.ne' p)
  let C' := finiteAcousticPointCoefficients .transition ε α L 0 0 p
  have hS := congrFun (seedInner_outerExactCoefficients hε.ne' α L Ω) p
  have hS₁ (i j : Fin 6) : C'.1 i j = seedInnerEntry ε i j * C.1 i j :=
    congrFun (congrFun (congrArg Prod.fst hS) i) j
  have hS₂ (i : Fin 3) (a c : Fin 6) : C'.2.1 i.succ a c = seedInnerFactor ε a c * C.2.1 i.succ a c :=
    congrFun (congrFun (congrFun (congrArg (fun X ↦ X.2.1) hS) (Sum.inr i)) a) c
  have hi : 0 < (ε ^ 2)⁻¹ := by positivity
  have hmass (i j : Fin 6) : |C'.1 i j - seedInnerMass ε A g i j| ≤ ε ^ 2 := by
    have h₃ : |C.1 i j - outerChartRefMass ε A g i j| ≤ ε ^ 4 := by
      rw [← h₁]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (C.1 - _) i)).trans ((norm_fst_le _).trans h)
    rw [hS₁, ← seedInnerEntry_mul_mass, ← mul_sub, abs_mul]
    calc _ ≤ (ε ^ 2)⁻¹ * ε ^ 4 := mul_le_mul (abs_seedInnerEntry_le hε hε₁ i j) h₃ (abs_nonneg _) hi.le
      _ = ε ^ 2 := by field_simp
  have hε2 : 12 * ε ^ 2 ≤ μ := by
    have : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε₁ two_ne_zero
    linarith only [this, hεμ]
  have hsum (z : Vec) : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hlow (z : Vec) : μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C'.1 *ᵥ z) := by
    have h₃ := quad_le (Q := fun i j ↦ seedInnerMass ε A g i j) hmass z
    have h₄ := seedInnerMass_lower hε hε₁ hμ hμ₁ hA hA' hK hKε hg z
    have h₅ : ((6 : ℕ) : ℝ) * ε ^ 2 * ∑ i, z i ^ 2 ≤ μ / 2 * ∑ i, z i ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (hsum z)
      push_cast
      linarith only [hε2]
    have h₇ : -(((6 : ℕ) : ℝ) * ε ^ 2 * ∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of C'.1 *ᵥ z) - z ⬝ᵥ (seedInnerMass ε A g *ᵥ z) := (abs_le.mp h₃).1
    have h₈ := mul_nonneg hμ.le (hsum z)
    clear h₃
    generalize z ⬝ᵥ (Matrix.of C'.1 *ᵥ z) = x at h₇ ⊢
    generalize z ⬝ᵥ (seedInnerMass ε A g *ᵥ z) = x' at h₄ h₇
    generalize ((6 : ℕ) : ℝ) * ε ^ 2 * ∑ i, z i ^ 2 = y at h₅ h₇
    generalize ∑ i, z i ^ 2 = t at h₄ h₅ h₈ ⊢
    linarith only [h₄, h₅, h₇, h₈]
  obtain ⟨hsymm, hnonneg⟩ := seedBuffered_modifiedMatrix_nonneg_of_mass .transition ε α L 0 0 p hμ.le hlow
  have hbd : ε * |FiniteGraphNormalization.transition.b ε p.speed| ≤ 2 := by
    change ε * |p.speed / 2| ≤ 2
    rw [abs_div, abs_two]
    have := mul_le_mul hε₁ hd (abs_nonneg _) zero_le_one
    linarith only [this]
  refine ⟨hlow, ?_, hbd, hsymm, hnonneg, fun u ↦ ?_, fun u ↦ ?_⟩
  · have h₃ := hmass 1 1
    rw [show seedInnerMass ε A g 1 1 = (ε ^ 2)⁻¹ * A from rfl] at h₃
    change μ / 3 ≤ C'.1 1 1
    linarith only [(abs_le.mp h₃).1, hA, hε2, hμ]
  · let Q : Fin 3 → Fin 3 → ℝ := fun i j => C'.1 i.succ.succ.succ j.succ.succ.succ
    have h₃ := quad_le (R := Q) (Q := fun i j => if i = j then 1 else 0) (δ := ε ^ 2) (fun i j => by
      have := hmass i.succ.succ.succ j.succ.succ.succ
      convert this using 3
      fin_cases i <;> fin_cases j <;> rfl) u
    have h₄ : u ⬝ᵥ (Matrix.of (fun i j : Fin 3 => if i = j then (1 : ℝ) else 0) *ᵥ u) =
        ∑ i, u i ^ 2 := by
      simp [Matrix.mulVec, dotProduct, pow_two]
    have hsum : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h₅ : ((3 : ℕ) : ℝ) * ε ^ 2 * ∑ i, u i ^ 2 ≤ 1 * ∑ i, u i ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hsum
      push_cast
      linarith only [hε2, hμ₁]
    rw [h₄] at h₃
    refine le_trans (le_of_eq ?_) (show u ⬝ᵥ (Matrix.of Q *ᵥ u) ≤ _ by
      linarith only [(abs_le.mp h₃).2, h₅, hsum])
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), Fin.cases_zero, Fin.cases_succ,
      zero_mul, mul_zero, zero_add]
    rfl
  · have hT (i : Fin 3) : |u i * (acousticOuterPhysicalSignedPrincipal .transition ε p.speed α L p.height
        (finiteAcousticPointJet .transition ε 0 p) p.shear (Matrix.of p.frame)).2.1 i.succ| ≤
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
      have h₀ : C'.2.1 i.succ 1 1 = C.2.1 i.succ 1 1 := by
        have hf : seedInnerFactor ε 1 1 = 1 := by
          change -(ε ^ 2)⁻¹ * -ε ^ 2 = 1
          field_simp
        rw [hS₂, hf, one_mul]
      have h₅ : C'.2.1 i.succ 1 1 = (acousticOuterPhysicalSignedPrincipal .transition ε p.speed α L
          p.height (finiteAcousticPointJet .transition ε 0 p) p.shear (Matrix.of p.frame)).2.1 i.succ := by
        refine (sub_eq_self (a := (acousticOuterPhysicalSignedPrincipal .transition ε p.speed α L
          p.height (finiteAcousticPointJet .transition ε 0 p) p.shear (Matrix.of p.frame)).2.1 i.succ)
            (b := _ * finiteGraphE0 i.succ)).mpr ?_
        simp [finiteGraphE0]
      have h₆ : |-(b.1.1.1.1 * g i) / (2 * ε ^ 2)| ≤ 2 * K := by
        rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * ε ^ 2),
          div_le_iff₀ (by positivity)]
        calc |b.1.1.1.1| * |g i| ≤ 4 * (K * ε ^ 2) := mul_le_mul hd' (hg i) (abs_nonneg _) (by norm_num)
          _ = _ := by ring
      rw [h₄, ← h₀, h₅] at h₃
      rw [abs_mul, mul_comm]
      refine mul_le_mul ?_ (Real.abs_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (u i))
        (Finset.mem_univ i))) (abs_nonneg _) (by positivity)
      have h₇ := abs_sub_abs_le_abs_sub ((acousticOuterPhysicalSignedPrincipal .transition ε p.speed α L
        p.height (finiteAcousticPointJet .transition ε 0 p) p.shear (Matrix.of p.frame)).2.1 i.succ)
          (-(b.1.1.1.1 * g i) / (2 * ε ^ 2))
      linarith only [h₃, h₆, h₇]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hT i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    push_cast
    have h₈ : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε₁ (by norm_num)
    linarith only [h₈, hε2, hμ₁]

end NLW
