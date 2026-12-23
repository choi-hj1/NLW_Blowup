module

public import NLW.Acoustic.BaseFamilyOuterPrincipal
import all NLW.Acoustic.ShiftedPhysicalCompletion
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Pointwise outgoing coefficient estimates

Section 4.4 ((4.20)), and Section 6.2, (6.9). The clock coefficient of the outgoing normalization is
the coefficient `𝒜(R) = 1/R - κ + ∂_ΩB/ε - |∇B|²/(4 ε²)` of (4.1) up to terms of size `α`, the
spatial block of the principal matrix is the angular coefficient together with the completed radial
direction, and the transport components are bounded by the normalized graph gradient.
-/

public section

noncomputable section

open Set
open scoped BigOperators Matrix

namespace NLW

/-- The principal part of the scaled outer equation as an explicit linear form
in the ten second derivatives. -/
theorem acousticOuterPrincipal_apply_explicit (α L κ : ℝ) (p : AcousticOuterFirstJet)
    (K : AcousticOuterSecondJet) :
    let b := ScaledAcousticJet.angularCoeff α L κ
    let N := 2 * p.1 - α * κ * p.1 ^ 2 - α * b * (p.2.2.1 * p.2.2.1 + p.2.2.2 * p.2.2.2)
    let m := 1 - α * κ * p.1
    let w := 1 + α * p.2.1
    acousticOuterPrincipal α L κ p K =
      (κ - 2 * m ^ 2 / N) * K 0 + (1 + 2 * α) * m / w * K 1 +
        (-((1 + 2 * α) * N * α / (2 * w ^ 2))) * K 2 +
        4 * α * b * m * p.2.2.1 / N * K 3 + 4 * α * b * m * p.2.2.2 / N * K 4 +
        (-((1 + 2 * α) * α * b * p.2.2.1 / w)) * K 5 +
        (-((1 + 2 * α) * α * b * p.2.2.2 / w)) * K 6 +
        (b / 2 - α ^ 2 * b ^ 2 * p.2.2.1 ^ 2 / N) * K 7 +
        (-(2 * α ^ 2 * b ^ 2 * p.2.2.1 * p.2.2.2 / N)) * K 8 +
        (b / 2 - α ^ 2 * b ^ 2 * p.2.2.2 ^ 2 / N) * K 9 := by
  intro b N m w
  set j := acousticOuterJet p K with hj
  set j₀ := acousticOuterJet p 0 with hj₀
  have e₁ : j.numeratorκ α L κ = j₀.numeratorκ α L κ + 2 * m * K 0 -
      2 * α * b * (p.2.2.1 * K 3 + p.2.2.2 * K 4) := by
    simp only [hj, hj₀, ScaledAcousticJet.numeratorκ, ScaledAcousticJet.gradGκ,
      ScaledAcousticJet.gradSq, acousticOuterJet, Pi.zero_apply, b, m]
    ring
  have e₂ : j.gradGNumerator α L κ = j₀.gradGNumerator α L κ +
      4 * m * (p.2.2.1 * K 3 + p.2.2.2 * K 4) -
      2 * α * b * (p.2.2.1 ^ 2 * K 7 + 2 * p.2.2.1 * p.2.2.2 * K 8 + p.2.2.2 ^ 2 * K 9) := by
    simp only [hj, hj₀, ScaledAcousticJet.gradGNumerator, ScaledAcousticJet.gradGκ,
      ScaledAcousticJet.hessGG, acousticOuterJet, Pi.zero_apply, b, m]
    ring
  have e₃ : j.numeratorA α L κ = j₀.numeratorA α L κ + 2 * m * K 1 -
      2 * α * b * (p.2.2.1 * K 5 + p.2.2.2 * K 6) := by
    simp only [hj, hj₀, ScaledAcousticJet.numeratorA, ScaledAcousticJet.gradGa,
      acousticOuterJet, Pi.zero_apply, b, m]
    ring
  have hN : j.numerator α L κ = N := rfl
  have hN₀ : j₀.numerator α L κ = N := rfl
  have hw : j.slope α = w := rfl
  have hw₀ : j₀.slope α = w := rfl
  have h₁ : j.R = p.1 ∧ j₀.R = p.1 := ⟨rfl, rfl⟩
  have h₂ : j.Rκ = K 0 ∧ j₀.Rκ = 0 := ⟨rfl, rfl⟩
  have h₃ : j.Gaa = K 2 ∧ j₀.Gaa = 0 := ⟨rfl, rfl⟩
  have h₄ : j.lapG = K 7 + K 9 ∧ j₀.lapG = 0 := ⟨rfl, by
    simp [hj₀, ScaledAcousticJet.lapG, acousticOuterJet]⟩
  have hb : ScaledAcousticJet.angularCoeff α L κ = b := rfl
  change j.scaledRhs α L κ 0 - j₀.scaledRhs α L κ 0 = _
  simp only [ScaledAcousticJet.scaledRhs, e₁, e₂, e₃, hN, hN₀, hw, hw₀, h₁.1, h₁.2, h₂.1, h₂.2,
    h₃.1, h₃.2, h₄.1, h₄.2, hb]
  have hm : 1 - α * κ * p.1 = m := rfl
  simp only [hm, div_eq_mul_inv, mul_inv]
  clear_value b N m w
  ring

/-- The frame of the outgoing principal coefficient in explicit form: the
column of the normal derivative is `(-1, τ) / d`, the clock column is `ε⁻¹`
in the time slot, and the rotation columns are the frame coefficients
divided by `ε`. -/
theorem acousticOuterSignedFrame_outgoing_eq (ε d : ℝ) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) :
    let τ₀ := ε⁻¹ * YB 0
    let τ₁ := ε⁻¹ * ∑ j : Fin 3, X 0 j * YB j.succ
    let τ₂ := ε⁻¹ * ∑ j : Fin 3, X 1 j * YB j.succ
    acousticOuterSignedFrame .outgoing ε d YB (ε⁻¹ • X) =
      !![-(1 / d), 0, 0, 0, 0;
         τ₀ / d, ε⁻¹, 0, 0, 0;
         τ₁ / d, 0, ε⁻¹ * X 0 0, ε⁻¹ * X 0 1, ε⁻¹ * X 0 2;
         τ₂ / d, 0, ε⁻¹ * X 1 0, ε⁻¹ * X 1 1, ε⁻¹ * X 1 2] := by
  intro τ₀ τ₁ τ₂
  set W : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of (Fin.cases (ε⁻¹ • finiteGraphE0) (fun i => Fin.cases 0 ((ε⁻¹ • X) i))) with hW
  have h0 : ∀ j, acousticOuterSignedFrame .outgoing ε d YB (ε⁻¹ • X) 0 j =
      Fin.cases (-d)⁻¹ (fun _ => 0) j := fun _ => rfl
  have h1 : ∀ i, acousticOuterSignedFrame .outgoing ε d YB (ε⁻¹ • X) (Fin.succ i) 0 =
      -(W i ⬝ᵥ YB) / (-d) := fun _ => rfl
  have h2 : ∀ i j, acousticOuterSignedFrame .outgoing ε d YB (ε⁻¹ • X) (Fin.succ i) (Fin.succ j) =
      W i j := fun _ _ => rfl
  have w0 : W 0 ⬝ᵥ YB = τ₀ := by
    have : W 0 = ε⁻¹ • finiteGraphE0 := rfl
    rw [this]
    simp [τ₀, dotProduct, finiteGraphE0]
  have w1 : W 1 ⬝ᵥ YB = τ₁ := by
    have : W 1 = Fin.cases (motive := fun _ => ℝ) 0 ((ε⁻¹ • X) 0) := rfl
    rw [this]
    simp [τ₁, dotProduct, Fin.sum_univ_succ (n := 3), Finset.mul_sum, mul_assoc]
  have w2 : W 2 ⬝ᵥ YB = τ₂ := by
    have : W 2 = Fin.cases (motive := fun _ => ℝ) 0 ((ε⁻¹ • X) 1) := rfl
    rw [this]
    simp [τ₂, dotProduct, Fin.sum_univ_succ (n := 3), Finset.mul_sum, mul_assoc]
  have hd : ∀ z : ℝ, -z / -d = z / d := fun z => neg_div_neg_eq z d
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [h0]
    refine Fin.cases ?_ (fun j => ?_) j
    · change (-d)⁻¹ = -(1 / d)
      rw [inv_neg, one_div]
    · change (0 : ℝ) = _
      fin_cases j <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [h1, hd]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) i) i
      · rw [w0]; rfl
      · rw [show (Fin.succ (0 : Fin 2) : Fin 3) = 1 from rfl, w1]; rfl
      · rw [show (Fin.succ (Fin.succ (0 : Fin 1)) : Fin 3) = 2 from rfl, w2]; rfl
    · rw [h2]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) i) i <;>
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j =>
          Fin.cases ?_ (fun j => j.elim0) j) j) j) j <;>
        first | rfl | exact mul_one _ | exact mul_zero _

/-- The jet of the actual outgoing state: the reference jet plus the normalized
velocity in `R`, and the graph gradient times half the velocity together with
the rescaled gradient unknowns in the tangential entries. -/
theorem finiteAcousticPointJet_outgoing_eq {ε : ℝ} (hε : ε ≠ 0) (p : FiniteAcousticPoint)
    (hd : p.speed ≠ 0) (hs : p.undoShift = 1) :
    let v := finiteGraphOrdinaryVelocity ε (FiniteGraphNormalization.outgoing.eta ε) (p.2 1)
      (fun i : Fin 4 => p.2 i.succ.succ)
    finiteAcousticPointJet .outgoing ε 0 p =
      (p.prevFirst.1 + v,
        p.prevFirst.2.1 - (ε⁻¹ * p.shear 0) * v / 2 - (ε ^ 2)⁻¹ * p.2 2,
        p.prevFirst.2.2.1 - (ε⁻¹ * ∑ j : Fin 3, p.frame 0 j * p.shear j.succ) * v / 2 -
          ∑ j : Fin 3, p.frame 0 j * p.2 j.succ.succ.succ,
        p.prevFirst.2.2.2 - (ε⁻¹ * ∑ j : Fin 3, p.frame 1 j * p.shear j.succ) * v / 2 -
          ∑ j : Fin 3, p.frame 1 j * p.2 j.succ.succ.succ) := by
  intro v
  have hv : v = finiteGraphOrdinaryVelocity ε (FiniteGraphNormalization.outgoing.eta ε) (p.2 1)
      (fun i : Fin 4 => p.2 i.succ.succ) := rfl
  unfold finiteAcousticPointJet
  simp only [← hv, hs, mul_one, acousticOuterShiftFirst, zero_mul, sub_zero]
  have hf : acousticTrialPointFrame .outgoing ε p =
      acousticOuterSignedFrame .outgoing ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame) := rfl
  rw [hf, acousticOuterSignedFrame_outgoing_eq]
  have h2 : (p.2 (Fin.succ (Fin.succ (0 : Fin 4)))) = p.2 2 := rfl
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp [FiniteGraphNormalization.potentialVariationScale, FiniteGraphNormalization.b,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, finiteGraphWeight, ← h2, Matrix.of_apply] <;>
    field_simp <;> ring

private theorem abs_mul_le_of_abs_le_one {τ x c : ℝ} (hτ : |τ| ≤ 1) (hx : |x| ≤ c) :
    |τ * x| ≤ c := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg x) hτ).trans hx

/-- The sizes of the ten principal coefficients near `R = 1` with a small
exponent: the radial coefficient is `κ - 1 / R`, the mixed radial-clock
coefficient is one, the angular coefficient is one half, and all others are
of the size of `α`. -/
private theorem outgoing_slot_bounds {α L κ R Ga G₁ G₂ : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 1000)
    (hL : |L| ≤ 1) (hκ : |κ| ≤ 2) (hR : R ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hGa : |Ga| ≤ 1)
    (hG₁ : |G₁| ≤ 1) (hG₂ : |G₂| ≤ 1) :
    let b := ScaledAcousticJet.angularCoeff α L κ
    let N := 2 * R - α * κ * R ^ 2 - α * b * (G₁ * G₁ + G₂ * G₂)
    let m := 1 - α * κ * R
    let w := 1 + α * Ga
    |b - 1| ≤ 8 * α ∧ b ∈ Icc (99 / 100 : ℝ) (101 / 100) ∧ 0 < N ∧
      |2 * m ^ 2 / N - 1 / R| ≤ 200 * α ∧
      |(1 + 2 * α) * m / w - 1| ≤ 10 * α ∧
      |-((1 + 2 * α) * N * α / (2 * w ^ 2))| ≤ 10 * α ∧
      |4 * α * b * m * G₁ / N| ≤ 40 * α ∧ |4 * α * b * m * G₂ / N| ≤ 40 * α ∧
      |-((1 + 2 * α) * α * b * G₁ / w)| ≤ 10 * α ∧
      |-((1 + 2 * α) * α * b * G₂ / w)| ≤ 10 * α ∧
      |α ^ 2 * b ^ 2 * G₁ ^ 2 / N| ≤ α ∧ |α ^ 2 * b ^ 2 * G₂ ^ 2 / N| ≤ α ∧
      |-(2 * α ^ 2 * b ^ 2 * G₁ * G₂ / N)| ≤ α := by
  intro b N m w
  obtain ⟨hR₁, hR₂⟩ := hR
  have hαL : |α * L| ≤ α := by
    rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_of_le_one_right hα hL
  have hαLκ : |α * L * κ| ≤ 2 * α := by
    rw [abs_mul, mul_comm 2 α]
    exact mul_le_mul hαL hκ (abs_nonneg _) hα
  have hden : (99 / 100 : ℝ) ≤ 1 - α * L * κ := by
    have := (abs_le.mp hαLκ).2
    linarith only [this, hα₁]
  have hden₀ : 0 < 1 - α * L * κ := lt_of_lt_of_le (by norm_num) hden
  set r := (1 - α * L) / (1 - α * L * κ) with hr
  have hb : b = r ^ 2 := rfl
  have hr₁ : |r - 1| ≤ 31 / 10 * α := by
    have he : r - 1 = (α * L * κ - α * L) / (1 - α * L * κ) := by
      rw [hr, div_sub_one hden₀.ne']
      ring
    rw [he, abs_div, abs_of_pos hden₀, div_le_iff₀ hden₀]
    have hn : |α * L * κ - α * L| ≤ 3 * α := by
      refine (abs_sub _ _).trans ?_
      linarith only [hαL, hαLκ]
    have := mul_le_mul_of_nonneg_left hden (show 0 ≤ 31 / 10 * α by positivity)
    linarith only [hn, this, hα]
  have hr₂ := abs_le.mp hr₁
  have hb₁ : |b - 1| ≤ 8 * α := by
    have he : b - 1 = (r - 1) * (r + 1) := by rw [hb]; ring
    have hp : |r + 1| ≤ 201 / 100 := by
      rw [abs_le]
      constructor <;> linarith only [hr₂.1, hr₂.2, hα₁]
    rw [he, abs_mul]
    refine (mul_le_mul hr₁ hp (abs_nonneg _) (by positivity)).trans ?_
    linarith only [hα]
  have hbI : b ∈ Icc (99 / 100 : ℝ) (101 / 100) := by
    have := abs_le.mp hb₁
    constructor <;> linarith only [this.1, this.2, hα₁]
  have hb₀ : 0 ≤ b := le_trans (by norm_num) hbI.1
  have hbabs : |b| ≤ 101 / 100 := by rw [abs_of_nonneg hb₀]; exact hbI.2
  have hακR : |α * κ * R| ≤ 3 * α := by
    have h1 : |α * κ| ≤ 2 * α := by
      rw [abs_mul, abs_of_nonneg hα, mul_comm 2 α]
      exact mul_le_mul_of_nonneg_left hκ hα
    have h2 : |R| ≤ 3 / 2 := by
      rw [abs_le]
      constructor <;> linarith only [hR₁, hR₂]
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
    linarith only [hα]
  have hm₁ : |m - 1| ≤ 3 * α := by
    have he : m - 1 = -(α * κ * R) := by simp only [m]; ring
    rwa [he, abs_neg]
  have hm₂ := abs_le.mp hm₁
  have hmabs : |m| ≤ 101 / 100 := by
    rw [abs_le]
    constructor <;> linarith only [hm₂.1, hm₂.2, hα₁]
  have hw₁ : |w - 1| ≤ α := by
    have he : w - 1 = α * Ga := by simp only [w]; ring
    rw [he, abs_mul, abs_of_nonneg hα]
    exact mul_le_of_le_one_right hα hGa
  have hw₂ := abs_le.mp hw₁
  have hw₀ : (999 / 1000 : ℝ) ≤ w := by linarith only [hw₂.1, hα₁]
  have hwpos : 0 < w := lt_of_lt_of_le (by norm_num) hw₀
  have hsq : G₁ * G₁ + G₂ * G₂ ≤ 2 := by
    have h1 := abs_le.mp hG₁
    have h2 := abs_le.mp hG₂
    nlinarith only [h1.1, h1.2, h2.1, h2.2]
  have hsq₀ : 0 ≤ G₁ * G₁ + G₂ * G₂ := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hN₁ : |N - 2 * R| ≤ 8 * α := by
    have he : N - 2 * R = -(α * κ * R * R) - α * (b * (G₁ * G₁ + G₂ * G₂)) := by
      simp only [N]; ring
    have h1 : |α * κ * R * R| ≤ 9 / 2 * α := by
      have h2 : |R| ≤ 3 / 2 := by
        rw [abs_le]
        constructor <;> linarith only [hR₁, hR₂]
      rw [abs_mul]
      refine (mul_le_mul hακR h2 (abs_nonneg _) (by positivity)).trans ?_
      linarith only [hα]
    have h3 : |α * (b * (G₁ * G₁ + G₂ * G₂))| ≤ 21 / 10 * α := by
      rw [abs_of_nonneg (mul_nonneg hα (mul_nonneg hb₀ hsq₀))]
      have := mul_le_mul hbI.2 hsq hsq₀ (by norm_num)
      have := mul_le_mul_of_nonneg_left this hα
      linarith only [this, hα]
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith only [h1, h3, hα]
  have hN₂ := abs_le.mp hN₁
  have hN₀ : (99 / 100 : ℝ) ≤ N := by linarith only [hN₂.1, hα₁, hR₁]
  have hN₃ : N ≤ 31 / 10 := by linarith only [hN₂.2, hα₁, hR₂]
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN₀
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR₁
  have hs₀ : |2 * m ^ 2 / N - 1 / R| ≤ 200 * α := by
    have he : 2 * m ^ 2 / N - 1 / R = (2 * R * ((m - 1) * (m + 1)) - (N - 2 * R)) / (N * R) := by
      rw [div_sub_div _ _ hNpos.ne' hRpos.ne']
      ring
    have hp : |(m - 1) * (m + 1)| ≤ 7 * α := by
      have : |m + 1| ≤ 201 / 100 := by
        rw [abs_le]
        constructor <;> linarith only [hm₂.1, hm₂.2, hα₁]
      rw [abs_mul]
      refine (mul_le_mul hm₁ this (abs_nonneg _) (by positivity)).trans ?_
      linarith only [hα]
    have hn : |2 * R * ((m - 1) * (m + 1)) - (N - 2 * R)| ≤ 30 * α := by
      refine (abs_sub _ _).trans ?_
      have h2 : |2 * R| ≤ 3 := by
        rw [abs_le]
        constructor <;> linarith only [hR₁, hR₂]
      have : |2 * R * ((m - 1) * (m + 1))| ≤ 3 * (7 * α) := by
        rw [abs_mul]
        exact mul_le_mul h2 hp (abs_nonneg _) (by norm_num)
      linarith only [this, hN₁, hα]
    have hNR : (45 / 100 : ℝ) ≤ N * R := by
      have := mul_le_mul hN₀ hR₁ (by norm_num) hNpos.le
      linarith only [this]
    have hNR₀ : 0 < N * R := mul_pos hNpos hRpos
    rw [he, abs_div, abs_of_pos hNR₀, div_le_iff₀ hNR₀]
    have := mul_le_mul_of_nonneg_left hNR (show 0 ≤ 200 * α by positivity)
    linarith only [hn, this, hα]
  have h2α : |1 + 2 * α| ≤ 101 / 100 := by
    rw [abs_of_nonneg (by linarith only [hα])]
    linarith only [hα₁]
  have hs₁ : |(1 + 2 * α) * m / w - 1| ≤ 10 * α := by
    have he : (1 + 2 * α) * m / w - 1 = ((m - 1) + 2 * α * m - (w - 1)) / w := by
      rw [div_sub_one hwpos.ne']
      ring
    have hn : |(m - 1) + 2 * α * m - (w - 1)| ≤ 8 * α := by
      refine (abs_sub _ _).trans ?_
      have h2 : |2 * α * m| ≤ 2 * α * (101 / 100) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α)]
        exact mul_le_mul_of_nonneg_left hmabs (by positivity)
      have := abs_add_le (m - 1) (2 * α * m)
      linarith only [this, h2, hm₁, hw₁, hα]
    rw [he, abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos]
    have := mul_le_mul_of_nonneg_left hw₀ (show 0 ≤ 10 * α by positivity)
    linarith only [hn, this, hα]
  have hfrac : ∀ n d c : ℝ, 0 < d → |n| ≤ c * d → |n / d| ≤ c := fun n d c hd hn => by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact hn
  have hs₂ : |-((1 + 2 * α) * N * α / (2 * w ^ 2))| ≤ 10 * α := by
    rw [abs_neg]
    have hw2 : (99 / 100 : ℝ) ≤ w ^ 2 := by
      have := mul_le_mul hw₀ hw₀ (by norm_num) hwpos.le
      nlinarith only [this]
    refine hfrac _ _ _ (by positivity) ?_
    have h3 : |N| ≤ 31 / 10 := by rw [abs_of_pos hNpos]; exact hN₃
    have h4 : |(1 + 2 * α) * N| ≤ 101 / 100 * (31 / 10) := by
      rw [abs_mul]
      exact mul_le_mul h2α h3 (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_nonneg hα]
    have h5 := mul_le_mul_of_nonneg_right h4 hα
    have h6 := mul_le_mul_of_nonneg_left hw2 (show 0 ≤ 20 * α by positivity)
    linarith only [h5, h6, hα]
  have hs₃ : ∀ G : ℝ, |G| ≤ 1 → |4 * α * b * m * G / N| ≤ 40 * α := fun G hG => by
    refine hfrac _ _ _ hNpos ?_
    have h1 : |4 * α * b * m * G| ≤ 4 * α * (101 / 100) * (101 / 100) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * α)]
      have h2 : 4 * α * |b| * |m| ≤ 4 * α * (101 / 100) * (101 / 100) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbabs (by positivity)) hmabs (abs_nonneg _)
          (by positivity)
      exact (mul_le_of_le_one_right (by positivity) hG).trans h2
    have := mul_le_mul_of_nonneg_left hN₀ (show 0 ≤ 40 * α by positivity)
    linarith only [h1, this, hα]
  have hs₅ : ∀ G : ℝ, |G| ≤ 1 → |-((1 + 2 * α) * α * b * G / w)| ≤ 10 * α := fun G hG => by
    rw [abs_neg]
    refine hfrac _ _ _ hwpos ?_
    have h1 : |(1 + 2 * α) * α * b * G| ≤ 101 / 100 * α * (101 / 100) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα]
      have h2 : |1 + 2 * α| * α * |b| ≤ 101 / 100 * α * (101 / 100) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h2α hα) hbabs (abs_nonneg _) (by positivity)
      exact (mul_le_of_le_one_right (by positivity) hG).trans h2
    have := mul_le_mul_of_nonneg_left hw₀ (show 0 ≤ 10 * α by positivity)
    linarith only [h1, this, hα]
  have hquad : ∀ G H : ℝ, |G| ≤ 1 → |H| ≤ 1 → |α ^ 2 * b ^ 2 * G * H / N| ≤ α / 2 :=
    fun G H hG hH => by
    refine hfrac _ _ _ hNpos ?_
    have h1 : |α ^ 2 * b ^ 2 * G * H| ≤ α ^ 2 * (101 / 100) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hα]
      have h2 : α ^ 2 * |b| ^ 2 ≤ α ^ 2 * (101 / 100) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbabs 2) (by positivity)
      exact (mul_le_of_le_one_right (by positivity) hH).trans
        ((mul_le_of_le_one_right (by positivity) hG).trans h2)
    have h3 := mul_le_mul_of_nonneg_left hα₁ hα
    have := mul_le_mul_of_nonneg_left hN₀ (show 0 ≤ α / 2 by positivity)
    nlinarith only [h1, h3, this, hα]
  refine ⟨hb₁, hbI, hNpos, hs₀, hs₁, hs₂, hs₃ G₁ hG₁, hs₃ G₂ hG₂, hs₅ G₁ hG₁, hs₅ G₂ hG₂,
    ?_, ?_, ?_⟩
  · have h := hquad G₁ G₁ hG₁ hG₁
    rw [show α ^ 2 * b ^ 2 * G₁ ^ 2 = α ^ 2 * b ^ 2 * G₁ * G₁ by ring]
    linarith only [h, hα]
  · have h := hquad G₂ G₂ hG₂ hG₂
    rw [show α ^ 2 * b ^ 2 * G₂ ^ 2 = α ^ 2 * b ^ 2 * G₂ * G₂ by ring]
    linarith only [h, hα]
  · have h := hquad G₁ G₂ hG₁ hG₂
    rw [abs_neg, show 2 * α ^ 2 * b ^ 2 * G₁ * G₂ / N = 2 * (α ^ 2 * b ^ 2 * G₁ * G₂ / N) by ring,
      abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    linarith only [h]

/-- The entries of the pulled back principal tensor in the outgoing frame. -/
private theorem outgoing_section_tensor_entries (s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ d e τ₀ τ₁ τ₂ : ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) :
    let C : Matrix (Fin 4) (Fin 4) ℝ := !![2 * s₀, s₁, s₃ / 2, s₄ / 2;
      s₁, s₂, s₅ / 2, s₆ / 2; s₃ / 2, s₅ / 2, s₇, s₈ / 2; s₄ / 2, s₆ / 2, s₈ / 2, s₉]
    let S : Matrix (Fin 4) (Fin 5) ℝ := !![-(1 / d), 0, 0, 0, 0; τ₀ / d, e, 0, 0, 0;
      τ₁ / d, 0, e * X 0 0, e * X 0 1, e * X 0 2;
      τ₂ / d, 0, e * X 1 0, e * X 1 1, e * X 1 2]
    let M := acousticOuterSectionTensor C S
    let v₂ := -(s₃ / 2) + τ₀ * (s₅ / 2) + τ₁ * s₇ + τ₂ * (s₈ / 2)
    let v₃ := -(s₄ / 2) + τ₀ * (s₆ / 2) + τ₁ * (s₈ / 2) + τ₂ * s₉
    M 0 0 = (2 * s₀ - 2 * τ₀ * s₁ - τ₁ * s₃ - τ₂ * s₄ + τ₀ ^ 2 * s₂ + τ₀ * τ₁ * s₅ +
        τ₀ * τ₂ * s₆ + τ₁ ^ 2 * s₇ + τ₁ * τ₂ * s₈ + τ₂ ^ 2 * s₉) / d ^ 2 ∧
      (∀ i : Fin 3, M 0 i.succ.succ = e / d * (v₂ * X 0 i + v₃ * X 1 i)) ∧
      (∀ i j : Fin 3, M i.succ.succ j.succ.succ = e ^ 2 *
        (X 0 i * X 0 j * s₇ + (X 0 i * X 1 j + X 1 i * X 0 j) * (s₈ / 2) +
          X 1 i * X 1 j * s₉)) := by
  intro C S M v₂ v₃
  have h : ∀ a b : Fin 5, M a b = ∑ k : Fin 4, (∑ l : Fin 4, S l a * C l k) * S k b :=
    fun a b => by
    simp only [M, acousticOuterSectionTensor, Matrix.mul_apply, Matrix.transpose_apply]
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · rw [h]
    simp [C, S, Fin.sum_univ_four]
    ring
  · rw [h]
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) i) i <;>
      simp [C, S, v₂, v₃, Fin.sum_univ_four] <;> ring
  · rw [h]
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) i) i <;>
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) j <;>
      simp [C, S, Fin.sum_univ_four] <;> ring

/-- Section 6.2, (6.9), at a single point of the outgoing graph. Near `R = 1` with a height speed in
`[1/2, 2]`, normalized graph gradient of size `ε` and a frame which together with the radial
direction has norm at most one, the clock coefficient is at least `t / 3` as soon as its leading
part, the coefficient (4.1), is at least `t / 2`, the spatial block of the principal matrix is at
most `4`, and the transport is bounded. -/
theorem finiteAcousticOutgoingCoefficientEstimates_of_jet
    {ε α L K t : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 100) (hα : 0 ≤ α) (hαε : α ≤ ε ^ 5)
    (hL : |L| ≤ 1) (hK : 0 ≤ K) (hKε : K * ε ≤ 1) (p : FiniteAcousticPoint)
    (hd : p.speed ∈ Icc (1 / 2 : ℝ) 2) (hκ : |p.height| ≤ 2)
    (hframe : ∀ u : Fin 3 → ℝ, (∑ i, p.frame 0 i * u i) ^ 2 + (∑ i, p.frame 1 i * u i) ^ 2 +
      (∑ i, shiftedRotationKernel p.sphere i * u i) ^ 2 ≤ ∑ i, u i ^ 2)
    (hR : (finiteAcousticPointJet .outgoing ε 0 p).1 ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hGa : |(finiteAcousticPointJet .outgoing ε 0 p).2.1| ≤ 1)
    (hG₁ : |(finiteAcousticPointJet .outgoing ε 0 p).2.2.1| ≤ 1)
    (hG₂ : |(finiteAcousticPointJet .outgoing ε 0 p).2.2.2| ≤ 1)
    (hτ₀ : |ε⁻¹ * p.shear 0| ≤ K * ε)
    (hτ₁ : |ε⁻¹ * ∑ j : Fin 3, p.frame 0 j * p.shear j.succ| ≤ K * ε)
    (hτ₂ : |ε⁻¹ * ∑ j : Fin 3, p.frame 1 j * p.shear j.succ| ≤ K * ε)
    (ht : ε ^ 2 ≤ t)
    (hlead : t / 2 ≤ 1 / (finiteAcousticPointJet .outgoing ε 0 p).1 - p.height +
      ε⁻¹ * p.shear 0 -
      ((ε⁻¹ * ∑ j : Fin 3, p.frame 0 j * p.shear j.succ) ^ 2 +
        (ε⁻¹ * ∑ j : Fin 3, p.frame 1 j * p.shear j.succ) ^ 2) / 4) :
    FiniteAcousticOutgoingCoefficientEstimates ε α L 0 (4 * (K + 30)) t p := by
  have hεα : α ≤ ε := by
    refine hαε.trans ?_
    calc ε ^ 5 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le (by linarith only [hε₁]) (by norm_num)
      _ = ε := pow_one ε
  have hα₁ : α ≤ 1 / 1000 := by
    have h2 : ε ^ 5 ≤ (1 / 100) ^ 5 := pow_le_pow_left₀ hε.le hε₁ 5
    exact hαε.trans (h2.trans (by norm_num))
  have hd₀ : 0 < p.speed := lt_of_lt_of_le (by norm_num) hd.1
  set jet := finiteAcousticPointJet .outgoing ε 0 p with hjet
  set d := p.speed with hdd
  set κ := p.height with hκd
  set τ₀ := ε⁻¹ * p.shear 0 with hτ₀d
  set τ₁ := ε⁻¹ * ∑ j : Fin 3, p.frame 0 j * p.shear j.succ with hτ₁d
  set τ₂ := ε⁻¹ * ∑ j : Fin 3, p.frame 1 j * p.shear j.succ with hτ₂d
  have hτ₀₁ : |τ₀| ≤ 1 := hτ₀.trans hKε
  have hτ₁₁ : |τ₁| ≤ 1 := hτ₁.trans hKε
  have hτ₂₁ : |τ₂| ≤ 1 := hτ₂.trans hKε
  have hslot := outgoing_slot_bounds hα hα₁ hL hκ hR hGa hG₁ hG₂
  have happ := acousticOuterPrincipal_apply_explicit α L κ jet
  set b := ScaledAcousticJet.angularCoeff α L κ
  set N := 2 * jet.1 - α * κ * jet.1 ^ 2 -
    α * b * (jet.2.2.1 * jet.2.2.1 + jet.2.2.2 * jet.2.2.2) with hN
  set m := 1 - α * κ * jet.1 with hm
  set w := 1 + α * jet.2.1 with hw
  dsimp only at hslot
  obtain ⟨hb₁, hbI, hNpos, hs₀, hs₁, hs₂, hs₃, hs₄, hs₅, hs₆, hs₇, hs₉, hs₈⟩ := hslot
  set c₀ := κ - 2 * m ^ 2 / N with hc₀
  set c₁ := (1 + 2 * α) * m / w with hc₁
  set c₂ := -((1 + 2 * α) * N * α / (2 * w ^ 2)) with hc₂
  set c₃ := 4 * α * b * m * jet.2.2.1 / N with hc₃
  set c₄ := 4 * α * b * m * jet.2.2.2 / N with hc₄
  set c₅ := -((1 + 2 * α) * α * b * jet.2.2.1 / w) with hc₅
  set c₆ := -((1 + 2 * α) * α * b * jet.2.2.2 / w) with hc₆
  set c₇ := b / 2 - α ^ 2 * b ^ 2 * jet.2.2.1 ^ 2 / N with hc₇
  set c₈ := -(2 * α ^ 2 * b ^ 2 * jet.2.2.1 * jet.2.2.2 / N) with hc₈
  set c₉ := b / 2 - α ^ 2 * b ^ 2 * jet.2.2.2 ^ 2 / N with hc₉
  have hslots : acousticOuterSecondSlot α L κ jet = ![c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉] := by
    funext i
    have h := happ (Pi.single i 1)
    dsimp only at h
    unfold acousticOuterSecondSlot
    rw [h]
    fin_cases i <;> dsimp only <;>
      simp (decide := true) only [Pi.single_apply, ↓reduceIte, mul_zero, mul_one, add_zero,
        zero_add] <;> rfl
  have hC : acousticOuterPhysicalTensor α L κ jet = !![2 * c₀, c₁, c₃ / 2, c₄ / 2;
      c₁, c₂, c₅ / 2, c₆ / 2; c₃ / 2, c₅ / 2, c₇, c₈ / 2; c₄ / 2, c₆ / 2, c₈ / 2, c₉] := by
    unfold acousticOuterPhysicalTensor
    rw [hslots]
    rfl
  have hent := outgoing_section_tensor_entries c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ d ε⁻¹ τ₀ τ₁ τ₂
    (Matrix.of p.frame)
  set C : Matrix (Fin 4) (Fin 4) ℝ := !![2 * c₀, c₁, c₃ / 2, c₄ / 2;
      c₁, c₂, c₅ / 2, c₆ / 2; c₃ / 2, c₅ / 2, c₇, c₈ / 2; c₄ / 2, c₆ / 2, c₈ / 2, c₉] with hCd
  set S := acousticOuterSignedFrame .outgoing ε d p.shear (ε⁻¹ • Matrix.of p.frame) with hSd
  have hS : S = !![-(1 / d), 0, 0, 0, 0; τ₀ / d, ε⁻¹, 0, 0, 0;
      τ₁ / d, 0, ε⁻¹ * (Matrix.of p.frame) 0 0, ε⁻¹ * (Matrix.of p.frame) 0 1,
        ε⁻¹ * (Matrix.of p.frame) 0 2;
      τ₂ / d, 0, ε⁻¹ * (Matrix.of p.frame) 1 0, ε⁻¹ * (Matrix.of p.frame) 1 1,
        ε⁻¹ * (Matrix.of p.frame) 1 2] :=
    acousticOuterSignedFrame_outgoing_eq ε d p.shear (Matrix.of p.frame)
  dsimp only at hent
  rw [← hS] at hent
  obtain ⟨h00, h0i, hij⟩ := hent
  set M := acousticOuterSectionTensor C S with hMd
  have hsymm : M.IsSymm := by
    refine acoustic_outer_section_tensor_isSymm ?_ S
    refine Matrix.IsSymm.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> rfl
  have hP : acousticOuterPhysicalSignedPrincipal .outgoing ε d α L κ jet p.shear
      (Matrix.of p.frame) = acousticOuterGraphPrincipal (d / (2 * ε)) ((-(d * ε)) • M) := by
    unfold acousticOuterPhysicalSignedPrincipal acousticOuterSignedPrincipal
      acousticOuterSignedTensor
    rw [hC]
    rfl
  have hε₀ := hε.ne'
  have hd₁ := hd₀.ne'
  -- the clock coefficient
  have hA : (acousticOuterGraphPrincipal (d / (2 * ε)) ((-(d * ε)) • M)).1 =
      -(d ^ 2 / 2) * M 0 0 := by
    change d / (2 * ε) * (-(d * ε) * M 0 0) = _
    field_simp
  have hT : ∀ i : Fin 3, (acousticOuterGraphPrincipal (d / (2 * ε)) ((-(d * ε)) • M)).2.1 i.succ =
      -(d ^ 2) * M 0 i.succ.succ := by
    intro i
    change d / (2 * ε) * (-(d * ε) * M 0 i.succ.succ + -(d * ε) * M i.succ.succ 0) = _
    rw [hsymm.apply 0 i.succ.succ]
    field_simp
    ring
  have hMs : ∀ i j : Fin 3, (acousticOuterGraphPrincipal (d / (2 * ε)) ((-(d * ε)) • M)).2.2
      i.succ j.succ = 2 * ε ^ 2 * M i.succ.succ j.succ.succ := by
    intro i j
    change -(-(d * ε) * M i.succ.succ j.succ.succ) / (d / (2 * ε)) = _
    field_simp
  unfold FiniteAcousticOutgoingCoefficientEstimates
  dsimp only
  rw [← hjet, ← hdd, ← hκd, hP]
  refine ⟨?_, fun u => ?_, fun u => ?_⟩
  · rw [hA, h00]
    have he : -(d ^ 2 / 2) * ((2 * c₀ - 2 * τ₀ * c₁ - τ₁ * c₃ - τ₂ * c₄ + τ₀ ^ 2 * c₂ +
        τ₀ * τ₁ * c₅ + τ₀ * τ₂ * c₆ + τ₁ ^ 2 * c₇ + τ₁ * τ₂ * c₈ + τ₂ ^ 2 * c₉) / d ^ 2) =
        (1 / jet.1 - κ + τ₀ - (τ₁ ^ 2 + τ₂ ^ 2) / 4) +
        ((2 * m ^ 2 / N - 1 / jet.1) + τ₀ * (c₁ - 1) + (τ₁ * c₃ + τ₂ * c₄) / 2 -
          τ₀ * (τ₀ * c₂) / 2 - τ₀ * (τ₁ * c₅ + τ₂ * c₆) / 2 +
          (τ₁ * (τ₁ * (α ^ 2 * b ^ 2 * jet.2.2.1 ^ 2 / N)) +
            τ₂ * (τ₂ * (α ^ 2 * b ^ 2 * jet.2.2.2 ^ 2 / N)) - τ₁ * (τ₂ * c₈)) / 2 -
          (τ₁ * (τ₁ * (b - 1)) + τ₂ * (τ₂ * (b - 1))) / 4) := by
      rw [hc₀, hc₇, hc₉]
      field_simp
      ring
    rw [he]
    have e1 := (abs_le.mp hs₀).1
    have e2 := (abs_le.mp (abs_mul_le_of_abs_le_one hτ₀₁ hs₁)).1
    have e3 := (abs_le.mp (abs_mul_le_of_abs_le_one hτ₁₁ hs₃)).1
    have e4 := (abs_le.mp (abs_mul_le_of_abs_le_one hτ₂₁ hs₄)).1
    have e5 := (abs_le.mp (abs_mul_le_of_abs_le_one hτ₀₁
      (abs_mul_le_of_abs_le_one hτ₀₁ hs₂))).2
    have e6 := (abs_le.mp (abs_mul_le_of_abs_le_one hτ₀₁ ((abs_add_le _ _).trans
      (add_le_add (abs_mul_le_of_abs_le_one hτ₁₁ hs₅)
        (abs_mul_le_of_abs_le_one hτ₂₁ hs₆))))).2
    have e7 := (abs_le.mp (abs_mul_le_of_abs_le_one hτ₁₁
      (abs_mul_le_of_abs_le_one hτ₁₁ hs₇))).1
    have e8 := (abs_le.mp (abs_mul_le_of_abs_le_one hτ₂₁
      (abs_mul_le_of_abs_le_one hτ₂₁ hs₉))).1
    have e9 := (abs_le.mp (abs_mul_le_of_abs_le_one hτ₁₁
      (abs_mul_le_of_abs_le_one hτ₂₁ hs₈))).2
    have e10 := (abs_le.mp (abs_mul_le_of_abs_le_one hτ₁₁
      (abs_mul_le_of_abs_le_one hτ₁₁ hb₁))).2
    have e11 := (abs_le.mp (abs_mul_le_of_abs_le_one hτ₂₁
      (abs_mul_le_of_abs_le_one hτ₂₁ hb₁))).2
    have hsmall : 300 * α ≤ t / 6 := by
      have h1 : ε ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ hε.le hε₁ 3
      have h2 : ε ^ 5 = ε ^ 2 * ε ^ 3 := by ring
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
      have h4 := sq_nonneg ε
      linarith only [hαε, h2, h3, ht, h4]
    linarith only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hsmall, hlead, hα]
  -- the spatial block
  · have hkey := hframe u
    set Z₀ := ∑ i, p.frame 0 i * u i with hZ₀
    set Z₁ := ∑ i, p.frame 1 i * u i with hZ₁
    set Z₂ := ∑ i, shiftedRotationKernel p.sphere i * u i with hZ₂
    set A := (acousticOuterGraphPrincipal (d / (2 * ε)) ((-(d * ε)) • M)).1
    set T := (acousticOuterGraphPrincipal (d / (2 * ε)) ((-(d * ε)) • M)).2.1
    set Mm := (acousticOuterGraphPrincipal (d / (2 * ε)) ((-(d * ε)) • M)).2.2
    have hNe : ∀ i j : Fin 3, finiteGraphModifiedMatrix ε (FiniteGraphNormalization.outgoing.eta ε)
        A (FiniteGraphNormalization.outgoing.b ε d) T
        (finiteGraphComplete (shiftedRotationKernel p.sphere) Mm) i.succ j.succ =
        2 * (p.frame 0 i * p.frame 0 j * c₇ +
          (p.frame 0 i * p.frame 1 j + p.frame 1 i * p.frame 0 j) * (c₈ / 2) +
          p.frame 1 i * p.frame 1 j * c₉) +
        shiftedRotationKernel p.sphere i * shiftedRotationKernel p.sphere j := by
      intro i j
      have hw1 : ∀ k : Fin 3, finiteGraphWeight ε k.succ = 1 := fun k => by
        simp [finiteGraphWeight, Fin.succ_ne_zero]
      have he0 : ∀ k : Fin 3, finiteGraphE0 k.succ = 0 := fun k => by
        simp [finiteGraphE0, Fin.succ_ne_zero]
      rw [finite_graph_modified_matrix_apply, hw1, hw1]
      simp only [inv_one, one_mul, mul_one, finiteGraphShiftedMatrix, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, he0, mul_zero, zero_mul,
        add_zero, smul_zero, sub_zero]
      change Mm i.succ j.succ + shiftedRotationKernel p.sphere i *
        shiftedRotationKernel p.sphere j = _
      rw [show Mm i.succ j.succ = 2 * ε ^ 2 * M i.succ.succ j.succ.succ from hMs i j, hij]
      simp only [Matrix.of_apply]
      field_simp
    have hq : (Fin.cases 0 u) ⬝ᵥ (finiteGraphModifiedMatrix ε
        (FiniteGraphNormalization.outgoing.eta ε) A (FiniteGraphNormalization.outgoing.b ε d) T
        (finiteGraphComplete (shiftedRotationKernel p.sphere) Mm) *ᵥ Fin.cases 0 u) =
        2 * (c₇ * Z₀ ^ 2 + c₈ * (Z₀ * Z₁) + c₉ * Z₁ ^ 2) + Z₂ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ (n := 3), Fin.cases_zero,
        Fin.cases_succ, zero_mul, mul_zero, zero_add, hNe]
      simp only [hZ₀, hZ₁, hZ₂, Fin.sum_univ_three]
      ring
    refine hq.le.trans ?_
    have h7 : c₇ ≤ 3 / 4 := by
      have := (abs_le.mp hs₇).1
      rw [hc₇]
      linarith only [this, hbI.2, hα₁]
    have h9 : c₉ ≤ 3 / 4 := by
      have := (abs_le.mp hs₉).1
      rw [hc₉]
      linarith only [this, hbI.2, hα₁]
    have h8 : c₈ * (Z₀ * Z₁) ≤ 1 / 4 * (Z₀ ^ 2 + Z₁ ^ 2) := by
      have h1 : |c₈| ≤ 1 / 4 := hs₈.trans (hα₁.trans (by norm_num))
      have h2 : |Z₀ * Z₁| ≤ Z₀ ^ 2 + Z₁ ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith only [sq_nonneg (Z₀ - Z₁), sq_nonneg (Z₀ + Z₁)]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    have h7' := mul_le_mul_of_nonneg_right h7 (sq_nonneg Z₀)
    have h9' := mul_le_mul_of_nonneg_right h9 (sq_nonneg Z₁)
    have hu : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith only [h7', h9', h8, hkey, hu, sq_nonneg Z₀, sq_nonneg Z₁, sq_nonneg Z₂]
  -- the transport
  · have hkey := hframe u
    set Z₀ := ∑ i, p.frame 0 i * u i with hZ₀
    set Z₁ := ∑ i, p.frame 1 i * u i with hZ₁
    set v₂ := -(c₃ / 2) + τ₀ * (c₅ / 2) + τ₁ * c₇ + τ₂ * (c₈ / 2) with hv₂
    set v₃ := -(c₄ / 2) + τ₀ * (c₆ / 2) + τ₁ * (c₈ / 2) + τ₂ * c₉ with hv₃
    have hsum : (∑ i : Fin 3, u i *
        (acousticOuterGraphPrincipal (d / (2 * ε)) ((-(d * ε)) • M)).2.1 i.succ) =
        -(d * ε⁻¹) * (v₂ * Z₀ + v₃ * Z₁) := by
      simp only [hT, h0i, Matrix.of_apply, hZ₀, hZ₁, Fin.sum_univ_three]
      field_simp
      ring
    rw [hsum]
    have h7 : |c₇| ≤ 3 / 4 := by
      have h1 := abs_le.mp hs₇
      rw [abs_le, hc₇]
      constructor <;> linarith only [h1.1, h1.2, hbI.1, hbI.2, hα₁]
    have h9 : |c₉| ≤ 3 / 4 := by
      have h1 := abs_le.mp hs₉
      rw [abs_le, hc₉]
      constructor <;> linarith only [h1.1, h1.2, hbI.1, hbI.2, hα₁]
    have hv : |v₂| ≤ (K + 30) * ε ∧ |v₃| ≤ (K + 30) * ε := by
      have a3 := abs_le.mp hs₃
      have a4 := abs_le.mp hs₄
      have a5 := abs_le.mp (abs_mul_le_of_abs_le_one hτ₀₁ hs₅)
      have a6 := abs_le.mp (abs_mul_le_of_abs_le_one hτ₀₁ hs₆)
      have a8 := abs_le.mp (abs_mul_le_of_abs_le_one hτ₁₁ hs₈)
      have a8' := abs_le.mp (abs_mul_le_of_abs_le_one hτ₂₁ hs₈)
      have a7 : |τ₁ * c₇| ≤ K * ε := by
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (h7.trans (by norm_num))).trans hτ₁
      have a9 : |τ₂ * c₉| ≤ K * ε := by
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (h9.trans (by norm_num))).trans hτ₂
      have b7 := abs_le.mp a7
      have b9 := abs_le.mp a9
      constructor
      · rw [abs_le, hv₂]
        constructor <;>
          linarith only [a3.1, a3.2, a5.1, a5.2, a8'.1, a8'.2, b7.1, b7.2, hεα, hα]
      · rw [abs_le, hv₃]
        constructor <;>
          linarith only [a4.1, a4.2, a6.1, a6.2, a8.1, a8.2, b9.1, b9.2, hεα, hα]
    have hu : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hZ : |Z₀| ≤ Real.sqrt (∑ i, u i ^ 2) ∧ |Z₁| ≤ Real.sqrt (∑ i, u i ^ 2) := by
      constructor <;> refine Real.abs_le_sqrt ?_ <;>
        linarith only [hkey, sq_nonneg Z₀, sq_nonneg Z₁,
          sq_nonneg (∑ i, shiftedRotationKernel p.sphere i * u i)]
    have hsum2 : |v₂ * Z₀ + v₃ * Z₁| ≤ 2 * ((K + 30) * ε * Real.sqrt (∑ i, u i ^ 2)) := by
      have h0 : 0 ≤ (K + 30) * ε := mul_nonneg (by linarith only [hK]) hε.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e1 := mul_le_mul hv.1 hZ.1 (abs_nonneg _) h0
      have e2 := mul_le_mul hv.2 hZ.2 (abs_nonneg _) h0
      linarith only [e1, e2]
    rw [abs_mul, abs_neg, abs_of_pos (mul_pos hd₀ (inv_pos.mpr hε))]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hd.2 (inv_nonneg.mpr hε.le)) hsum2
      (abs_nonneg _) (mul_nonneg zero_le_two (inv_nonneg.mpr hε.le))).trans (le_of_eq ?_)
    field_simp
    ring

end NLW
