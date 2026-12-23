module

public import NLW.Acoustic.OutwardFoliationApproximation
public import NLW.Acoustic.OutwardFoliationSmoothing
public import NLW.Acoustic.AcousticTubeRealization
import all NLW.Acoustic.OutwardFoliationEnergy
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth coefficients with the same bounds and the spacelike condition

Lemma 6.5 and Theorem 3(ii), continuation across the light cone. The coefficients of the outward
equation have finitely many bounded derivatives on the cylinder and no regularity at its lateral
boundary. Dilation and mollification give coefficients that are smooth on the whole space, with
derivative bounds only on `‖y‖ ≤ R`. The spacelike condition and the positivity of the energy form
survive with half the constant, only on the annulus `(1+σ) t₀ < ‖y‖ < R (1+σ/2)`, not globally.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial
local notation "D" => timeLineOutwardContWordDeriv
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

/-- The symmetrized second order coefficients. -/
@[expose] def outwardFoliationSymmetrized (c : Q → ST → ℝ) (i j : Fin 4) (z : ST) : ℝ :=
  1 / 2 * (c (some (.inr (i, j))) z + c (some (.inr (j, i))) z)

section Algebra

private theorem outwardFoliation_bilinear_le {E : Fin 4 → Fin 4 → ℝ} {x y : Fin 4 → ℝ}
    {e α β : ℝ} (he : 0 ≤ e) (hα : 0 ≤ α) (hE : ∀ i j, |E i j| ≤ e) (hx : ∀ i, |x i| ≤ α)
    (hy : ∀ i, |y i| ≤ β) : |∑ i, ∑ j, E i j * x i * y j| ≤ 16 * (e * α * β) := by
  have h (i j : Fin 4) : |E i j * x i * y j| ≤ e * α * β := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hE i j) (hx i) (abs_nonneg _) he) (hy j) (abs_nonneg _)
      (mul_nonneg he hα)
  calc |∑ i, ∑ j, E i j * x i * y j| ≤ ∑ i, ∑ j, |E i j * x i * y j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, e * α * β :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
    _ = 16 * (e * α * β) := by simp only [Fin.sum_univ_four]; ring

private theorem outwardFoliation_bilinear_sub {A A' : Fin 4 → Fin 4 → ℝ} (x y : Fin 4 → ℝ) :
    ∑ i, ∑ j, (A' i j - A i j) * x i * y j =
      (∑ i, ∑ j, A' i j * x i * y j) - ∑ i, ∑ j, A i j * x i * y j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem outwardFoliation_energy_perturb {X X' Y Y' Z Z' e N L P μ : ℝ} (he : 0 ≤ e)
    (hN : 0 ≤ N) (hL : 0 ≤ L) (hP : 0 ≤ P) (hX : |X' - X| ≤ 16 * (e * L * L))
    (hX' : |X'| ≤ 16 * (N * L * L)) (hY : |Y' - Y| ≤ 16 * (e * L * P))
    (hY₁ : |Y| ≤ 16 * (N * L * P)) (hY₂ : |Y'| ≤ 16 * (N * L * P))
    (hZ : |Z' - Z| ≤ 16 * (e * P * P)) (hZ₁ : |Z| ≤ 16 * (N * P * P))
    (hs : 1536 * e * N * L ^ 2 ≤ μ / 2) (h : μ * P ^ 2 ≤ 2 * Y ^ 2 - X * Z) :
    μ / 2 * P ^ 2 ≤ 2 * Y' ^ 2 - X' * Z' := by
  have h₁ : |(Y' - Y) * (Y' + Y)| ≤ 16 * (e * L * P) * (32 * (N * L * P)) := by
    rw [abs_mul]
    refine mul_le_mul hY ?_ (abs_nonneg _) (by positivity)
    linarith [abs_add_le Y' Y]
  have h₂ : |(X' - X) * Z| ≤ 16 * (e * L * L) * (16 * (N * P * P)) := by
    rw [abs_mul]
    exact mul_le_mul hX hZ₁ (abs_nonneg _) (by positivity)
  have h₃ : |X' * (Z' - Z)| ≤ 16 * (N * L * L) * (16 * (e * P * P)) := by
    rw [abs_mul]
    exact mul_le_mul hX' hZ (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hs (sq_nonneg P)
  have e₁ : 2 * Y' ^ 2 - X' * Z' = 2 * Y ^ 2 - X * Z + 2 * ((Y' - Y) * (Y' + Y)) -
      (X' - X) * Z - X' * (Z' - Z) := by ring
  have e₂ : 1536 * e * N * L ^ 2 * P ^ 2 = 2 * (16 * (e * L * P) * (32 * (N * L * P))) +
      16 * (e * L * L) * (16 * (N * P * P)) + 16 * (N * L * L) * (16 * (e * P * P)) := by ring
  rw [e₁]
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2, (abs_le.mp h₃).2]

/-- The two coercivity conditions are stable under small changes of the
coefficients and under enlarging the covector. -/
private theorem outwardFoliation_coercive_perturb {A A' : Fin 4 → Fin 4 → ℝ} {ν : Fin 4 → ℝ}
    {M e L l μ : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e) (he₁ : e ≤ 1) (hL : 0 ≤ L) (hl : 1 ≤ l)
    (hμ : 0 < μ) (hA : ∀ i j, |A i j| ≤ M) (hd : ∀ i j, |A' i j - A i j| ≤ e)
    (hν : ∀ i, |l * ν i| ≤ L) (hs : 1536 * e * (M + 1) * L ^ 2 ≤ μ / 2)
    (h₁ : ∑ i, ∑ j, A i j * ν i * ν j ≤ -μ)
    (h₂ : ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤ 2 * (∑ i, ∑ j, A i j * ν i * p j) ^ 2 -
      (∑ i, ∑ j, A i j * ν i * ν j) * ∑ i, ∑ j, A i j * p i * p j) :
    (∑ i, ∑ j, A' i j * (l * ν i) * (l * ν j) ≤ -(μ / 2)) ∧
      ∀ p : Fin 4 → ℝ, μ / 2 * ∑ i, p i ^ 2 ≤
        2 * (∑ i, ∑ j, A' i j * (l * ν i) * p j) ^ 2 -
          (∑ i, ∑ j, A' i j * (l * ν i) * (l * ν j)) * ∑ i, ∑ j, A' i j * p i * p j := by
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have hA' (i j) : |A' i j| ≤ M + 1 := by
    have := abs_add_le (A i j) (A' i j - A i j)
    rw [add_sub_cancel] at this
    linarith [hA i j, hd i j]
  have hA₁ (i j) : |A i j| ≤ M + 1 := (hA i j).trans (by linarith)
  have eX : ∑ i, ∑ j, A i j * (l * ν i) * (l * ν j) = l ^ 2 * ∑ i, ∑ j, A i j * ν i * ν j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hX := outwardFoliation_bilinear_le he hL hd hν hν
  rw [outwardFoliation_bilinear_sub] at hX
  have hX' := outwardFoliation_bilinear_le (by positivity : 0 ≤ M + 1) hL hA' hν hν
  constructor
  · have h₃ : l ^ 2 * ∑ i, ∑ j, A i j * ν i * ν j ≤ -μ := by nlinarith
    have h₄ : 16 * (e * L * L) ≤ μ / 2 := by
      refine le_trans ?_ hs
      have : 0 ≤ e * L ^ 2 := by positivity
      have : 0 ≤ e * L ^ 2 * M := by positivity
      nlinarith
    rw [eX] at hX
    linarith [(abs_le.mp hX).2]
  · intro p
    have hp0 : 0 ≤ ∑ i, p i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    set P := Real.sqrt (∑ i, p i ^ 2) with hP
    have hP2 : P ^ 2 = ∑ i, p i ^ 2 := Real.sq_sqrt hp0
    have hp (i) : |p i| ≤ P := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i ↦ p i ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    have hP0 : 0 ≤ P := Real.sqrt_nonneg _
    have hY := outwardFoliation_bilinear_le he hL hd hν hp
    have hZ := outwardFoliation_bilinear_le he hP0 hd hp hp
    rw [outwardFoliation_bilinear_sub] at hY hZ
    rw [← hP2]
    refine outwardFoliation_energy_perturb he (by positivity : 0 ≤ M + 1) hL hP0 hX hX' hY
      (outwardFoliation_bilinear_le (by positivity) hL hA₁ hν hp)
      (outwardFoliation_bilinear_le (by positivity) hL hA' hν hp) hZ
      (outwardFoliation_bilinear_le (by positivity) hP0 hA₁ hp hp) hs ?_
    have eY : ∑ i, ∑ j, A i j * (l * ν i) * p j = l * ∑ i, ∑ j, A i j * ν i * p j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [eX, eY, hP2]
    have h₃ := mul_le_mul_of_nonneg_left (h₂ p) (sq_nonneg l)
    have h₄ : μ * ∑ i, p i ^ 2 ≤ l ^ 2 * (μ * ∑ i, p i ^ 2) :=
      le_mul_of_one_le_left (by positivity) hl2
    calc μ * ∑ i, p i ^ 2 ≤ _ := h₄.trans h₃
      _ = _ := by ring

end Algebra

/-- Scalars pass through the ordered derivatives. -/
theorem outwardFoliation_word_const_mul (l : List (Fin 4)) (r : ℝ) {f : ST → ℝ}
    (hf : ContDiff ℝ (l.length : ℕ) f) : D l (fun z ↦ r * f z) = fun z ↦ r * D l f z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hle : ((l.length : ℕ) : ℕ∞ω) ≤ ((i :: l).length : ℕ) := by
      exact_mod_cast (show l.length ≤ (i :: l).length by rw [List.length_cons]; omega)
    rw [outwardFoliation_word_cons, ih (hf.of_le hle), outwardFoliation_word_cons]
    funext z
    have hd : DifferentiableAt ℝ (D l f) z :=
      (contDiff_outwardFoliation_word (n := 1) l (hf.of_le (by
        exact_mod_cast (show 1 + l.length ≤ (i :: l).length by
          rw [List.length_cons]; omega)))).differentiable (by simp) z
    change fderiv ℝ (fun z ↦ r * D l f z) z _ = r * fderiv ℝ (D l f) z _
    rw [fderiv_const_mul hd]
    rfl

private theorem outwardFoliation_abs_covector_le (i : Fin 4) (z : ST) :
    |outwardFoliationCovector i z| ≤ 2 * ‖z.2‖ := by
  have hn : ‖(spacetimeBasisDirection i).2‖ ≤ 1 := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [spacetimeBasisDirection_zero]; simp
    · rw [spacetimeBasisDirection_succ]; simp
  rw [outwardFoliationCovector, abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) two_pos.le
  exact mul_le_of_le_one_right (norm_nonneg _) hn

/-- The operator with symmetrized second order part as a sum over the tube
indices. -/
private theorem outwardFoliation_operator_eq_sum (c : Q → ST → ℝ) {u : ST → ℝ}
    (hu : ContDiff ℝ (2 : ℕ) u) (z : ST) :
    outwardFoliationOperator (outwardFoliationSymmetrized c) (fun i ↦ c (some (.inl i)))
      (c none) u z = ∑ q, c q z * D (acousticTubeWord q) u z := by
  have hs (i j : Fin 4) : ∂ i (∂ j u) z = ∂ j (∂ i u) z :=
    congrFun (outwardFoliation_word_perm (List.Perm.swap j i []) hu) z
  have hsum : ∑ q : Q, c q z * D (acousticTubeWord q) u z = c none z * u z +
      ((∑ i, c (some (.inl i)) z * ∂ i u z) +
        ∑ i, ∑ j, c (some (.inr (i, j))) z * ∂ i (∂ j u) z) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have h : ∑ i, ∑ j, outwardFoliationSymmetrized c i j z * ∂ i (∂ j u) z =
      ∑ i, ∑ j, c (some (.inr (i, j))) z * ∂ i (∂ j u) z := by
    simp only [outwardFoliationSymmetrized, Fin.sum_univ_four, hs 1 0, hs 2 0, hs 3 0, hs 2 1,
      hs 3 1, hs 3 2]
    ring
  rw [hsum, outwardFoliationOperator, h]
  ring

/-- Section 6.5, Theorem 3(ii): smooth coefficients close to the given ones, with the same bounds
and half of the spacelike constant. The equation with the folded smooth coefficients differs from
the given one by a small multiple of the derivatives of order at most two. -/
theorem exists_outwardFoliation_smooth_coefficients {m : ℕ} (hm : 1 ≤ m) {M R μ t₀ σ : ℝ}
    (hM : 1 ≤ M) (hR : 0 < R) (hμ : 0 < μ) (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (hs₁ : M * R * σ ≤ 8) (hs₂ : 3072 * (M * R * σ) * (M + 1) * R ^ 2 ≤ μ / 2)
    {c : Q → ST → ℝ} (hc : ∀ q, ContDiffOn ℝ (m : ℕ) (c q) (Ω[R]))
    (hcb : ∀ q (v : List (Fin 4)), v.length ≤ m → ∀ z ∈ Ω[R], |D v (c q) z| ≤ M)
    (hcd : ∀ q, ∀ z ∈ Ω[R], ‖fderiv ℝ (c q) z‖ ≤ M)
    (hpos : ∀ z ∈ Ω[R], t₀ ≤ ‖z.2‖ →
      (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * outwardFoliationCovector i z *
        outwardFoliationCovector j z ≤ -μ) ∧
      ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
        2 * (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * outwardFoliationCovector i z *
          p j) ^ 2 -
        (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * outwardFoliationCovector i z *
          outwardFoliationCovector j z) *
            ∑ i, ∑ j, outwardFoliationSymmetrized c i j z * p i * p j) :
    ∃ (a : Fin 4 → Fin 4 → ST → ℝ) (b : Fin 4 → ST → ℝ) (c₀ : ST → ℝ),
      (∀ i j, ContDiff ℝ ∞ (a i j)) ∧ (∀ i, ContDiff ℝ ∞ (b i)) ∧ ContDiff ℝ ∞ c₀ ∧
      (∀ i j z, a i j z = a j i z) ∧
      (∀ v : List (Fin 4), v.length ≤ max m 1 → ∀ z : ST, ‖z.2‖ ≤ R →
        (∀ i j, |D v (a i j) z| ≤ M) ∧ (∀ i, |D v (b i) z| ≤ M) ∧ |D v c₀ z| ≤ M) ∧
      (∀ z : ST, (1 + σ) * t₀ < ‖z.2‖ → ‖z.2‖ < R * (1 + σ / 2) →
        OutwardFoliationRegular 0 M (μ / 2) a b c₀ z) ∧
      ∀ u : ST → ℝ, ContDiff ℝ (2 : ℕ) u → ∀ (N : ℝ) (z : ST), 1 ≤ N → |z.1| ≤ N → ‖z.2‖ < R →
        |(∑ q, c q z * D (acousticTubeWord q) u z) -
          outwardFoliationOperator (fun i j z ↦ a i j (outwardFoliationFold N z))
            (fun i z ↦ b i (outwardFoliationFold N z)) (fun z ↦ c₀ (outwardFoliationFold N z)) u z|
          ≤ M * (2 * σ * R + z.1 ^ 2 / N) * ∑ q, |D (acousticTubeWord q) u z| := by
  obtain ⟨A, hA⟩ := exists_outwardFoliation_coefficient_smoothing hR hσ hσ₁
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hmax : max m 1 = m := max_eq_left hm
  have hinf (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hq (q : Q) := hA m (c q) M hm (hc q) (hcb q) (hcd q)
  let s : Q → ST → ℝ := fun q ↦ A (c q)
  have hs (q : Q) : ContDiff ℝ ∞ (s q) := (hq q).1
  have hsb (q : Q) (v : List (Fin 4)) (hv : v.length ≤ m) (z : ST)
      (hz : ‖z.2‖ ≤ R * (1 + σ / 2)) : |D v (s q) z| ≤ M := (hq q).2.1 v hv z hz
  have hRσ : R ≤ R * (1 + σ / 2) := le_mul_of_one_le_right hR.le (by linarith)
  have hab (i j : Fin 4) (v : List (Fin 4)) (hv : v.length ≤ m) (z : ST)
      (hz : ‖z.2‖ ≤ R * (1 + σ / 2)) : |D v (outwardFoliationSymmetrized s i j) z| ≤ M := by
    have h₁ : ContDiff ℝ (v.length : ℕ) (s (some (.inr (i, j)))) := (hs _).of_le (hinf _)
    have h₂ : ContDiff ℝ (v.length : ℕ) (s (some (.inr (j, i)))) := (hs _).of_le (hinf _)
    have e : D v (outwardFoliationSymmetrized s i j) z =
        1 / 2 * (D v (s (some (.inr (i, j)))) z + D v (s (some (.inr (j, i)))) z) := by
      change D v (fun z ↦ 1 / 2 * (s (some (.inr (i, j))) z + s (some (.inr (j, i))) z)) z = _
      rw [outwardFoliation_word_const_mul v _ (h₁.add h₂), outwardFoliation_word_add v h₁ h₂]
    have b₁ := abs_le.mp (hsb (some (.inr (i, j))) v hv z hz)
    have b₂ := abs_le.mp (hsb (some (.inr (j, i))) v hv z hz)
    rw [e, abs_le]
    constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2]
  -- the point obtained by contraction
  have hl0 : 0 < 1 + σ := by linarith
  let w : ST → ST := fun z ↦ (z.1, (1 + σ)⁻¹ • z.2)
  have hw (q : Q) (z : ST) (hz : ‖z.2‖ ≤ R * (1 + σ / 2)) :
      w z ∈ Ω[R] ∧ |s q z - c q (w z)| ≤ M * R * σ / 8 := by
    obtain ⟨h₁, h₂⟩ := (hq q).2.2 z hz
    refine ⟨⟨mem_univ _, mem_ball_zero_iff.mpr (h₁.trans_le (sub_le_self _ (by positivity)))⟩,
      h₂.trans_eq (by ring)⟩
  refine ⟨outwardFoliationSymmetrized s, fun i ↦ s (some (.inl i)), s none, fun i j ↦
    contDiff_const.mul ((hs _).add (hs _)), fun i ↦ hs _, hs _, fun i j z ↦ ?_,
    fun v hv z hz ↦ ?_, fun z hz₁ hz₂ ↦ ⟨fun v hv ↦ ?_, ?_⟩, fun u hu N z hN hzN hz ↦ ?_⟩
  · simp only [outwardFoliationSymmetrized]
    ring
  · rw [hmax] at hv
    have hz' := hz.trans hRσ
    exact ⟨fun i j ↦ hab i j v hv z hz', fun i ↦ hsb _ v hv z hz', hsb _ v hv z hz'⟩
  · have hv' : v.length ≤ m := hv.trans (by simpa using hm)
    exact ⟨fun i j ↦ hab i j v hv' z hz₂.le, fun i ↦ hsb _ v hv' z hz₂.le, hsb _ v hv' z hz₂.le⟩
  · -- the spacelike condition
    have hwz := (hw none z hz₂.le).1
    have hwt : t₀ ≤ ‖(w z).2‖ := by
      change t₀ ≤ ‖(1 + σ)⁻¹ • z.2‖
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, le_inv_mul_iff₀ hl0]
      exact hz₁.le
    obtain ⟨h₁, h₂⟩ := hpos (w z) hwz hwt
    have hcov (i : Fin 4) : outwardFoliationCovector i z =
        (1 + σ) * outwardFoliationCovector i (w z) := by
      change _ = (1 + σ) * (2 * ⟪(1 + σ)⁻¹ • z.2, (spacetimeBasisDirection i).2⟫_ℝ)
      rw [real_inner_smul_left, outwardFoliationCovector]
      field_simp
    have hnn : 0 ≤ M * R * σ := by positivity
    have hp := outwardFoliation_coercive_perturb (A := fun i j ↦ outwardFoliationSymmetrized c i j (w z))
      (A' := fun i j ↦ outwardFoliationSymmetrized s i j z)
      (ν := fun i ↦ outwardFoliationCovector i (w z)) (M := M) (e := M * R * σ / 8) (L := 4 * R)
      (l := 1 + σ) hM0 (by positivity) (by linarith) (by positivity) (by linarith) hμ
      (fun i j ↦ by
        have b₁ := abs_le.mp (hcb (some (.inr (i, j))) [] (Nat.zero_le _) (w z) hwz)
        have b₂ := abs_le.mp (hcb (some (.inr (j, i))) [] (Nat.zero_le _) (w z) hwz)
        rw [outwardFoliation_word_nil] at b₁ b₂
        rw [outwardFoliationSymmetrized, abs_le]
        constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2])
      (fun i j ↦ by
        have b₁ := abs_le.mp (hw (some (.inr (i, j))) z hz₂.le).2
        have b₂ := abs_le.mp (hw (some (.inr (j, i))) z hz₂.le).2
        rw [outwardFoliationSymmetrized, outwardFoliationSymmetrized, abs_le]
        constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2])
      (fun i ↦ by
        rw [← hcov i]
        refine (outwardFoliation_abs_covector_le i z).trans ?_
        have : R * (1 + σ / 2) ≤ R * 2 := mul_le_mul_of_nonneg_left (by linarith) hR.le
        linarith)
      (by
        refine le_trans (le_of_eq ?_) hs₂
        ring) h₁ h₂
    simp only [← hcov] at hp
    exact hp
  · -- the difference of the operators
    have hz' : ‖z.2‖ ≤ R * (1 + σ / 2) := hz.le.trans hRσ
    have hN0 : 0 < N := zero_lt_one.trans_le hN
    have hop : outwardFoliationOperator
        (fun i j z ↦ outwardFoliationSymmetrized s i j (outwardFoliationFold N z))
        (fun i z ↦ s (some (.inl i)) (outwardFoliationFold N z))
        (fun z ↦ s none (outwardFoliationFold N z)) u z =
        ∑ q, s q (outwardFoliationFold N z) * D (acousticTubeWord q) u z :=
      outwardFoliation_operator_eq_sum (fun q z ↦ s q (outwardFoliationFold N z)) hu z
    have hcoef (q : Q) : |c q z - s q (outwardFoliationFold N z)| ≤
        M * (2 * σ * R + z.1 ^ 2 / N) := by
      have hzΩ : z ∈ Ω[R] := ⟨mem_univ _, mem_ball_zero_iff.mpr hz⟩
      obtain ⟨hwz, h₂⟩ := hw q z hz'
      have hO : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
      have hd (x : ST) (hx : x ∈ Ω[R]) : DifferentiableAt ℝ (c q) x :=
        ((hc q).contDiffAt (hO.mem_nhds hx)).differentiableAt (by
          exact_mod_cast (Nat.pos_iff_ne_zero.mp hm))
      have h₁ : |c q z - c q (w z)| ≤ M * (σ * R) := by
        have h := (convex_univ.prod (convex_ball (0 : Space) R)).norm_image_sub_le_of_norm_fderiv_le
          hd (hcd q) hwz hzΩ
        refine h.trans (mul_le_mul_of_nonneg_left ?_ hM0)
        have e : z - w z = ((0 : ℝ), (1 - (1 + σ)⁻¹) • z.2) := by
          refine Prod.ext (sub_self _) ?_
          change z.2 - (1 + σ)⁻¹ • z.2 = _
          rw [sub_smul, one_smul]
        have hi : 1 - (1 + σ)⁻¹ ≤ σ := by
          have h₀ : (1 + σ) * (1 + σ)⁻¹ = 1 := mul_inv_cancel₀ hl0.ne'
          have h₁ : 1 - (1 + σ)⁻¹ = σ * (1 + σ)⁻¹ := by linear_combination -h₀
          rw [h₁]
          exact mul_le_of_le_one_right hσ.le (inv_le_one_of_one_le₀ (by linarith))
        have hi0 : 0 ≤ 1 - (1 + σ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
        rw [e, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
          Real.norm_of_nonneg hi0]
        exact mul_le_mul hi hz.le (norm_nonneg _) hσ.le
      have h₃ := abs_comp_outwardFoliationFold_sub_le hN0 ((hs q).of_le (by exact_mod_cast hinf 1))
        (z := z) (B := M) (fun t ↦ hsb q [0] (by simpa using hm) (t, z.2) hz') hzN
      have e : c q z - s q (outwardFoliationFold N z) = (c q z - c q (w z)) -
          (s q z - c q (w z)) - (s q (outwardFoliationFold N z) - s q z) := by ring
      have hr : 0 ≤ M * R * σ := by positivity
      rw [e, abs_le]
      constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1,
        (abs_le.mp h₂).2, (abs_le.mp h₃).1, (abs_le.mp h₃).2]
    rw [hop, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hcoef q) (abs_nonneg _)

end NLW
