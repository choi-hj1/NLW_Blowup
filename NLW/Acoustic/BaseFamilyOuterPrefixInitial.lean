module

public import NLW.Acoustic.BaseFamilyOuterPrefixGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixReference
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import all NLW.Acoustic.BaseFamilyOuterPrefixBulk
import all NLW.Acoustic.BaseFamilyOuterPrefixComposition
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.FiniteTrialCoefficientJets
import NLW.Acoustic.FinitePhysicalEnergyGronwall
import NLW.Acoustic.BaseFamilyOuterPrincipal

/-! # Mixed words near the initial time

Section 6.3, the energy at the initial time. The equation expresses each time derivative through
spatial words. Each use costs the inverse of the mass and one coefficient bound, so small spatial
words of the data give small mixed words, with a loss that is a fixed power of the coefficient
bounds.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet
local notation "mixedSource" => finiteAcousticMixedSource
local notation "ω" => mixedWordWeight
local notation "ord" => mixedParabolicOrder
local notation "𝒲" => graphWordsThrough MixedLetter

local instance instCompactSpaceUnitSphereBaseFamilyOuterPrefixInitial :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem parabolicOrder_eq (w : List MixedLetter) :
    ord w = 2 * mixedTime w + (mixedSpace w).length := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    cases j with
    | none =>
      change ord w + 2 = 2 * (mixedTime w + 1) + (mixedSpace w).length
      omega
    | some j =>
      change ord w + 1 = 2 * mixedTime w + ((mixedSpace w).length + 1)
      omega

private theorem parabolicOrder_splits {w : List MixedLetter}
    {p : List MixedLetter × List MixedLetter} (hp : p ∈ graphWordSplits w) :
    ord p.1 + ord p.2 = ord w := by
  induction w generalizing p with
  | nil =>
    simp only [graphWordSplits, List.mem_singleton] at hp
    subst p
    rfl
  | cons i w ih =>
    simp only [graphWordSplits, List.mem_append, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hp <;> have h := ih hq <;> cases i <;>
      simp only [mixedParabolicOrder] <;> omega

/-- A positive mass matrix is inverted with the inverse of its lower bound. -/
theorem norm_le_of_mass_lower {A : Mat} {c : ℝ} (hc : 0 < c) {z : Vec}
    (h : c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of A *ᵥ z)) :
    ‖z‖ ≤ 6 / c * ‖Matrix.of A *ᵥ z‖ := by
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  have h₁ := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z) hc.le
  have h₂ := (le_abs_self _).trans (abs_dotProduct_le_norm z (Matrix.of A *ᵥ z))
  have h₃ : ‖z‖ * (c * ‖z‖) ≤ ‖z‖ * (6 * ‖Matrix.of A *ᵥ z‖) := by
    linarith only [h, h₁, h₂]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  exact le_of_mul_le_mul_left h₃ hz

/-- A bound for all coefficient words along a solution with words at most `1`. -/
noncomputable def outgoingCoefficientSize (Λ C w₀ : ℝ) (M : ℕ) : ℝ :=
  Λ + C * w₀⁻¹ + outgoingDifferenceConstant Λ M

/-- The factor lost when one time derivative is computed from the equation. -/
noncomputable def outgoingInitialFactor (Λ C w₀ c : ℝ) (M : ℕ) : ℝ :=
  1 + 6 / c * (1 + outgoingCoefficientSize Λ C w₀ M *
    (mixedCommutatorConstant M + 6 + 18 * (Fintype.card L : ℝ)))

theorem outgoingCoefficientSize_nonneg {Λ C w₀ : ℝ} (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hw : 0 < w₀)
    (M : ℕ) : 0 ≤ outgoingCoefficientSize Λ C w₀ M := by
  have := outgoingDifferenceConstant_nonneg hΛ M
  unfold outgoingCoefficientSize
  positivity

theorem one_le_outgoingInitialFactor {Λ C w₀ c : ℝ} (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hw : 0 < w₀)
    (hc : 0 < c) (M : ℕ) : 1 ≤ outgoingInitialFactor Λ C w₀ c M := by
  have := outgoingCoefficientSize_nonneg hΛ hC hw M
  have := mixedCommutatorConstant_nonneg M
  unfold outgoingInitialFactor
  exact le_add_of_nonneg_right (by positivity)

section Evolution

variable {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c D : ℝ} {k M : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  {C m₀ Λ lam tau θ r ρ w₀ : ℝ} {bg : Jet FiniteAcousticBackground} {A₀ R₀ : Jet Mat}
  {S₀ : L → Jet Mat} {f₀ : Jet Vec} {A R : Jet Mat} {T : L → Jet Mat} {f : Jet Vec}

/-- The reference coefficient words are bounded without weights. -/
private theorem reference_words_le
    (hE : BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hw₀ : 0 < w₀)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (hω : ∀ p : List MixedLetter, p.length ≤ M → w₀ ≤ θ * ω lam tau p)
    {t : ℝ} (ht : t ∈ Ioo a D) (x : X) (p : List MixedLetter) (hp : p.length ≤ M) :
    ‖A₀ p t x‖ ≤ Λ + C * w₀⁻¹ ∧ ‖R₀ p t x‖ ≤ Λ + C * w₀⁻¹ ∧
      ∀ j, ‖S₀ j p t x‖ ≤ Λ + C * w₀⁻¹ := by
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hCw : 0 ≤ C * w₀⁻¹ := by positivity
  have hωp := (mixedWordWeight_pos hl hτ p).le
  have hdiv {y : ℝ} (hy : 0 ≤ y) (h : ω lam tau p * (θ * y) ≤ C) : y ≤ Λ + C * w₀⁻¹ := by
    have h₁ : w₀ * y ≤ C :=
      (mul_le_mul_of_nonneg_right (hω p hp) hy).trans (le_trans (le_of_eq (by ring)) h)
    have h₂ : y ≤ C * w₀⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hw₀, mul_comm]
      exact h₁
    linarith only [h₂, hΛ₀]
  have hdiv' {y : ℝ} (hy : 0 ≤ y) (h : ω lam tau p * y ≤ C) : y ≤ Λ + C * w₀⁻¹ :=
    hdiv hy ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hy hθ₁) hωp).trans h)
  have hW := hE.words t ht x
  rcases p.length.eq_zero_or_pos with h₀ | h₀
  · obtain rfl := List.eq_nil_of_length_eq_zero h₀
    have hn := hE.derivative_le t ht x 0 (by simpa using hr) 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, ← hE.read t ht x] at hn
    have h₁ := (norm_fst_le _).trans hn
    have h₂ := (norm_snd_le _).trans hn
    have h₃ := (norm_fst_le _).trans h₂
    have h₄ := (norm_fst_le _).trans ((norm_snd_le _).trans h₂)
    have hle : Λ ≤ Λ + C * w₀⁻¹ := le_add_of_nonneg_right hCw
    exact ⟨h₁.trans hle, h₄.trans hle, fun j ↦
      ((norm_le_pi_norm (fun j ↦ S₀ j [] t x) j).trans h₃).trans hle⟩
  · exact ⟨hdiv' (norm_nonneg _) ((hW.mass p h₀ hp).trans (mul_le_of_le_one_right hC hτ₁)),
      hdiv (norm_nonneg _) ((mul_le_mul_of_nonneg_left
        (mul_norm_le_norm_outgoingScaleMat hθ hθ₁ _) hωp).trans (hW.reaction p hp)),
      fun j ↦ hdiv' (norm_nonneg _) ((hW.flux j p h₀ hp).trans (mul_le_of_le_one_right hC hl₁))⟩

/-- All coefficient words along a solution whose words through the same
parabolic order are at most `1`. -/
theorem BaseFamilyOuterReferenceEstimates.coefficient_le
    (hE : BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (h : EvolutionCoefficientJets .outgoing hε α ℓ δ γ J Ω B a b k G A R T f)
    (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hw₀ : 0 < w₀)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (hω : ∀ p : List MixedLetter, p.length ≤ M → w₀ ≤ θ * ω lam tau p)
    (hbD : b ≤ D) (hMk : M ≤ k) {t : ℝ} (ht : t ∈ Ioo a b) (x : X)
    (hu : ‖mixedJet 1 G [] t x‖ ≤ r) (p : List MixedLetter) (hp : p.length ≤ M)
    (h₁ : ∀ q, ord q ≤ ord p → ‖mixedJet 1 G q t x‖ ≤ 1) :
    ‖A p t x‖ ≤ outgoingCoefficientSize Λ C w₀ M ∧
      ‖R p t x‖ ≤ outgoingCoefficientSize Λ C w₀ M ∧
      ∀ j, ‖T j p t x‖ ≤ outgoingCoefficientSize Λ C w₀ M := by
  obtain ⟨dA, dR, dT⟩ := hE.coefficient_sub_le_of_order hL hc F hF hB h hΛ hr hbD le_rfl hMk
    (low := M) (by omega) ht x hu p hp (fun q _ hq ↦ h₁ q hq) zero_le_one (fun q _ hq ↦ h₁ q hq)
  obtain ⟨eA, eR, eT⟩ := reference_words_le hE hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω
    ⟨ht.1, ht.2.trans_le hbD⟩ x p hp
  have hcomb {P Q : Mat} (hd : ‖P - Q‖ ≤ outgoingDifferenceConstant Λ M * 1)
      (hq : ‖Q‖ ≤ Λ + C * w₀⁻¹) : ‖P‖ ≤ outgoingCoefficientSize Λ C w₀ M := by
    have := norm_le_norm_add_norm_sub' P Q
    unfold outgoingCoefficientSize
    linarith only [this, hd, hq]
  exact ⟨hcomb dA eA, hcomb dR eR, fun j ↦ hcomb (dT j) (eT j)⟩

private theorem norm_tail_le {P : Jet Mat} {u : Jet Vec} {v e : List MixedLetter} {t : ℝ} {x : X}
    {Z H : ℝ} {n : ℕ} (hZ : 0 ≤ Z)
    (hP : ∀ p, ord p ≤ ord v → ‖P p t x‖ ≤ Z) (hu : ∀ p, ord p ≤ n → ‖u p t x‖ ≤ H)
    (hn : ord v + ord e ≤ n + 1) :
    ‖productTail P (fun p ↦ u (p ++ e)) v t x‖ ≤
      ((graphWordCoefficientSplits v).length : ℝ) * (6 * Z * H) := by
  apply norm_listSum_le
  intro p hp
  have hh := graphWordCoefficientSplits_lengths hp
  have hs := coefficientSplit_order hp
  have ho := parabolicOrder_splits (mem_splits_of_mem_tail hp)
  have hpos : 0 < p.1.length := by omega
  have h₁ := length_le_mixedParabolicOrder p.1
  refine (norm_mixed_mulVec_le _ _).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hP _ (by omega)) (by norm_num))
    (hu _ (by rw [mixedParabolicOrder_append]; omega)) (norm_nonneg _) (by positivity)

/-- One step in the parabolic order: the equation expresses a word with a
time letter through words of smaller order. -/
private theorem time_word_le {t : ℝ} {x : X} {u : Jet Vec} {v : List MixedLetter} {n : ℕ}
    {Z H : ℝ} (hZ : 0 ≤ Z) (hH : 0 ≤ H) (hn : ord v + 1 = n) (hvM : v.length ≤ M) (hc : 0 < c)
    (hmass : ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (A [] t x) *ᵥ z))
    (heq : Matrix.of (A [] t x) *ᵥ u (none :: v) t x +
      (∑ j, Matrix.of (T j [] t x) *ᵥ u (some j :: v) t x) =
      Matrix.of (R [] t x) *ᵥ u v t x + mixedSource A R T f u v t x)
    (hA : ∀ p, ord p ≤ ord v → ‖A p t x‖ ≤ Z ∧ ‖R p t x‖ ≤ Z ∧ ∀ j, ‖T j p t x‖ ≤ Z)
    (hf : ‖f v t x‖ ≤ H) (hu : ∀ p, ord p ≤ n → ‖u p t x‖ ≤ H) :
    ‖u (none :: v) t x‖ ≤ 6 / c * (1 + Z *
      (mixedCommutatorConstant M + 6 + 18 * (Fintype.card L : ℝ))) * H := by
  have hv : ‖u v t x‖ ≤ H := hu v (by omega)
  have hj (j : L) : ‖u (some j :: v) t x‖ ≤ H := hu _ (by change ord v + 1 ≤ n; omega)
  have hj' (j : L) : ‖u (v ++ [some j]) t x‖ ≤ H :=
    hu _ (by rw [mixedParabolicOrder_append]; change ord v + 1 ≤ n; omega)
  obtain ⟨-, hR₀, hT₀⟩ := hA [] (Nat.zero_le _)
  let N := ((graphWordCoefficientSplits v).length : ℝ) * (6 * Z * H)
  have hmul {P : Mat} {z : Vec} (hP : ‖P‖ ≤ Z) {y : ℝ} (hz : ‖z‖ ≤ y) :
      ‖Matrix.of P *ᵥ z‖ ≤ 6 * Z * y :=
    (norm_mixed_mulVec_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hz
      (norm_nonneg _) (by positivity))
  have hsum {z : L → Vec} {y : ℝ} (h : ∀ j, ‖z j‖ ≤ y) :
      ‖∑ j, z j‖ ≤ (Fintype.card L : ℝ) * y := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ h j).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hRt : ‖productTail R u v t x‖ ≤ N := by
    have h := norm_tail_le (e := []) hZ (fun p hp ↦ (hA p hp).2.1) hu
      (by change ord v + 0 ≤ n + 1; omega)
    simpa only [List.append_nil] using h
  have hAt : ‖productTail A (fun p ↦ u (p ++ [none])) v t x‖ ≤ N :=
    norm_tail_le hZ (fun p hp ↦ (hA p hp).1) hu (by change ord v + 2 ≤ n + 1; omega)
  have hTt (j : L) : ‖productTail (T j) (fun p ↦ u (p ++ [some j])) v t x‖ ≤ N :=
    norm_tail_le hZ (fun p hp ↦ (hA p hp).2.2 j) hu (by change ord v + 1 ≤ n + 1; omega)
  have hBt (j : L) : ‖Matrix.of (T j [] t x) *ᵥ (u (some j :: v) t x - u (v ++ [some j]) t x)‖ ≤
      6 * Z * (H + H) :=
    hmul (hT₀ j) ((norm_sub_le _ _).trans (add_le_add (hj j) (hj' j)))
  have htri : ‖mixedSource A R T f u v t x‖ ≤ ‖f v t x‖ + ‖productTail R u v t x‖ +
      ‖productTail A (fun p ↦ u (p ++ [none])) v t x‖ +
      ‖∑ j, productTail (T j) (fun p ↦ u (p ++ [some j])) v t x‖ +
      ‖∑ j, Matrix.of (T j [] t x) *ᵥ (u (some j :: v) t x - u (v ++ [some j]) t x)‖ := by
    unfold finiteAcousticMixedSource
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hst := hsum hTt
  have hsb := hsum hBt
  have hsf := hsum (z := fun j ↦ Matrix.of (T j [] t x) *ᵥ u (some j :: v) t x)
    (fun j ↦ hmul (hT₀ j) (hj j))
  have hr := hmul hR₀ hv
  have hconst : (2 + (Fintype.card L : ℝ)) * ((graphWordCoefficientSplits v).length : ℝ) * 6 ≤
      mixedCommutatorConstant M := by
    refine le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ tangentialBracketSize_nonneg j))) (Finset.single_le_sum
      (f := fun w : List MixedLetter ↦
        (2 + (Fintype.card L : ℝ)) * ((graphWordCoefficientSplits w).length : ℝ) * 6 +
          6 * (w.length : ℝ) * ∑ j : L, tangentialBracketSize j)
      (fun w _ ↦ add_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ tangentialBracketSize_nonneg j)))
      (mem_graphWordsThrough.mpr hvM))
  have hconst' := mul_le_mul_of_nonneg_right hconst (mul_nonneg hZ hH)
  have hAu : ‖Matrix.of (A [] t x) *ᵥ u (none :: v) t x‖ ≤
      (1 + Z * (mixedCommutatorConstant M + 6 + 18 * (Fintype.card L : ℝ))) * H := by
    rw [eq_sub_of_add_eq heq]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    dsimp only [N] at hRt hAt hst
    linarith only [htri, hf, hRt, hAt, hst, hsb, hsf, hr, hconst']
  refine (norm_le_of_mass_lower hc (hmass _)).trans ?_
  rw [mul_assoc (6 / c)]
  exact mul_le_mul_of_nonneg_left hAu (by positivity)

/-- Section 6.3, the energy at the initial time: at one point of the slab, small spatial words and a
small residual make all mixed words small. -/
theorem BaseFamilyOuterReferenceEstimates.mixedJet_le_of_spatial
    (hE : BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hw₀ : 0 < w₀)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (hω : ∀ p : List MixedLetter, p.length ≤ M → w₀ ≤ θ * ω lam tau p)
    (hbD : b ≤ D) (hMk : M ≤ k) {t : ℝ} (ht : t ∈ Ioo a b) (x : X) {h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    (hρ : ρ ≤ h₀) (hsp : ∀ q : List L, q.length ≤ M → ‖G q t x‖ ≤ h₀)
    (h₁ : outgoingInitialFactor Λ C w₀ c M ^ M * h₀ ≤ 1)
    (h₂ : outgoingInitialFactor Λ C w₀ c M ^ M * h₀ ≤ r)
    (n : ℕ) (hn : n ≤ M) (w : List MixedLetter) (hw : ord w ≤ n) :
    ‖mixedJet 1 G w t x‖ ≤ outgoingInitialFactor Λ C w₀ c M ^ n * h₀ := by
  obtain ⟨A, R, T, f, hjets⟩ := hL.exists_coefficientJets hc F hF hB
  set Γ := outgoingInitialFactor Λ C w₀ c M with hΓ
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΓ₁ : 1 ≤ Γ := one_le_outgoingInitialFactor hΛ₀ hC hw₀ hc M
  have hZ := outgoingCoefficientSize_nonneg hΛ₀ hC hw₀ M
  have hpow {i j : ℕ} (hij : i ≤ j) : Γ ^ i * h₀ ≤ Γ ^ j * h₀ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΓ₁ hij) hh₀
  have hspace (w : List MixedLetter) (h₀' : mixedTime w = 0) (hw : ord w ≤ M) :
      ‖mixedJet 1 G w t x‖ ≤ h₀ := by
    have ho := parabolicOrder_eq w
    simp only [finiteAcousticMixedJet, h₀', one_pow, one_smul, iteratedDeriv_zero]
    exact hsp _ (by omega)
  have hnil : ‖mixedJet 1 G [] t x‖ ≤ r := by
    refine (hspace [] rfl (Nat.zero_le _)).trans (le_trans ?_ h₂)
    simpa only [pow_zero, one_mul] using hpow (Nat.zero_le M)
  induction n generalizing w with
  | zero =>
    have ho := parabolicOrder_eq w
    simpa only [pow_zero, one_mul] using hspace w (by omega) (by omega)
  | succ n ih =>
    have ih' := ih (by omega)
    have ho := parabolicOrder_eq w
    rcases (mixedTime w).eq_zero_or_pos with h0 | hpos
    · refine (hspace w h0 (hw.trans hn)).trans ?_
      simpa only [pow_zero, one_mul] using hpow (Nat.zero_le (n + 1))
    by_cases hlt : ord w ≤ n
    · exact (ih' w hlt).trans (hpow (Nat.le_succ n))
    let v : List MixedLetter := List.replicate (mixedTime w - 1) none ++ (mixedSpace w).map some
    have hv := mixed_normal_form (mixedTime w - 1) (mixedSpace w)
    have hov : ord v = 2 * (mixedTime w - 1) + (mixedSpace w).length := by
      rw [parabolicOrder_eq, hv.1, hv.2]
    have hlen := length_le_mixedParabolicOrder v
    have hwv : mixedJet 1 G w t x = mixedJet 1 G (none :: v) t x := by
      have e₁ : mixedTime (none :: v) = mixedTime w := by
        change mixedTime v + 1 = _
        rw [hv.1]
        omega
      have e₂ : mixedSpace (none :: v) = mixedSpace w := hv.2
      simp only [finiteAcousticMixedJet, e₁, e₂]
    have hH : 0 ≤ Γ ^ n * h₀ := by positivity
    have hsmall (p : List MixedLetter) (hp : ord p ≤ n) : ‖mixedJet 1 G p t x‖ ≤ 1 :=
      (ih' p hp).trans ((hpow (by omega : n ≤ M)).trans h₁)
    have hstep := time_word_le (M := M) (u := mixedJet 1 G) (v := v) (n := n) (A := A) (R := R)
      (T := T) (f := f) (t := t) (x := x) hZ hH (by omega) (by omega) hc
      (fun z ↦ by
        have eq := finiteAcousticSectionCoefficientsOfPoint_apply .outgoing hε α ℓ δ γ
          ((B t).prodMk (G [] t))
          (fun y ↦ ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).2 y).1) x
        have e₁ := congrArg Prod.fst (hjets.read t (Ioo_subset_Icc_self ht) x)
        have e₂ := congrArg Prod.fst eq
        dsimp only at e₁ e₂
        rw [e₁, e₂]
        exact hL.pointMass (Ioo_subset_Icc_self ht) x z)
      (hL.mixed_equation hc F hF hB hjets v (by omega) ht x)
      (fun p hp ↦ hE.coefficient_le hL hc F hF hB hjets hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω hbD hMk ht x hnil p
        ((length_le_mixedParabolicOrder p).trans (by omega)) (fun q hq ↦ hsmall q (by omega)))
      (by
        rw [hE.forcing_eq hL hjets hbD le_rfl hMk v (by omega) ht x]
        refine ((hE.residual t ⟨ht.1, ht.2.trans_le hbD⟩ x v (by omega)).trans hρ).trans ?_
        simpa only [pow_zero, one_mul] using hpow (Nat.zero_le n))
      ih'
    rw [hwv]
    refine hstep.trans ?_
    rw [pow_succ', mul_assoc Γ]
    refine mul_le_mul_of_nonneg_right ?_ hH
    rw [hΓ, outgoingInitialFactor]
    exact le_add_of_nonneg_left zero_le_one

/-- The bound for the initial energy in terms of the mixed words. -/
noncomputable def outgoingInitialEnergy (Λ C w₀ : ℝ) (M l : ℕ) (H : ℝ) : ℝ :=
  ((𝒲 l).card : ℝ) * (216 * outgoingCoefficientSize Λ C w₀ M * H ^ 2 * outerTransverseVolume)

theorem outgoingInitialEnergy_nonneg {Λ C w₀ : ℝ} (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hw : 0 < w₀)
    (M l : ℕ) (H : ℝ) : 0 ≤ outgoingInitialEnergy Λ C w₀ M l H := by
  have := outgoingCoefficientSize_nonneg hΛ hC hw M
  have := outerTransverseVolume_nonneg
  unfold outgoingInitialEnergy
  positivity

/-- Section 6.3, the energy at the initial time: data whose spatial words through order `2 l` are
small have a small mixed energy at the initial time. -/
theorem BaseFamilyOuterReferenceEstimates.outgoingPrefixEnergy_initial_le
    (hE : BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (hab : a < b)
    (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hw₀ : 0 < w₀)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (hω : ∀ p : List MixedLetter, p.length ≤ M → w₀ ≤ θ * ω lam tau p)
    (hbD : b ≤ D) (hMk : M ≤ k) {l : ℕ} (hlM : 2 * l ≤ M) {σ : ℝ} (hσ : 0 < σ)
    (hdata : ∀ q : List L, q.length ≤ M → ‖G q a‖ ≤ σ) (hρ : 0 ≤ ρ)
    (h₁ : outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ) ≤ 1)
    (h₂ : outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ) ≤ r)
    (hEc : ContinuousOn (outgoingPrefixEnergy hε α ℓ δ γ θ lam tau a b l B G) (Icc a b)) :
    outgoingPrefixEnergy hε α ℓ δ γ θ lam tau a b l B G a ≤
      outgoingInitialEnergy Λ C w₀ M l (outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ)) := by
  classical
  set H := outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ) with hH
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΓ₁ := one_le_outgoingInitialFactor hΛ₀ hC hw₀ hc M
  have hh₀ : 0 ≤ 2 * σ + ρ := by positivity
  have hZ := outgoingCoefficientSize_nonneg hΛ₀ hC hw₀ M
  have hH₀ : 0 ≤ H := mul_nonneg (pow_nonneg (zero_le_one.trans hΓ₁) _) hh₀
  obtain ⟨A, R, T, f, hjets⟩ := hL.exists_coefficientJets hc F hF hB
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hnear : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b ∧ ∀ q ∈ graphWordsThrough L M, ‖G q t‖ ≤ 2 * σ := by
    have hI : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b := Ioo_mem_nhdsGT hab
    refine hI.and ?_
    rw [Filter.eventually_all_finset]
    intro q hq
    have hq' := mem_graphWordsThrough.mp hq
    have hcq := ((hL.2.2.1 q (hq'.trans hMk)).norm a haI).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
    exact (hcq.eventually (gt_mem_nhds ((hdata q hq').trans_lt (by linarith only [hσ])))).mono
      fun _ h ↦ h.le
  have hbound : ∀ᶠ t in 𝓝[>] a, outgoingPrefixEnergy hε α ℓ δ γ θ lam tau a b l B G t ≤
      outgoingInitialEnergy Λ C w₀ M l H := by
    filter_upwards [hnear] with t ⟨ht, hq⟩
    have hmix (x : X) (w : List MixedLetter) (hw : ord w ≤ M) : ‖mixedJet 1 G w t x‖ ≤ H :=
      hE.mixedJet_le_of_spatial hL hc F hF hB hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω hbD hMk ht x hh₀
        (by linarith only [hσ]) (fun q hq' ↦ (((G q t).norm_coe_le_norm x).trans
          (hq q (mem_graphWordsThrough.mpr hq'))).trans (le_add_of_nonneg_right hρ))
        h₁ h₂ M le_rfl w hw
    unfold outgoingPrefixEnergy outgoingInitialEnergy
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hvl := mem_graphWordsThrough.mp hv
    have hvo := mixedParabolicOrder_le v
    refine (integral_mono (integrable_of_continuous_outerTransverse (continuous_growthDensity _ _))
      (integrable_const (216 * outgoingCoefficientSize Λ C w₀ M * H ^ 2)) fun x ↦ ?_).trans_eq ?_
    · have hA := (hE.coefficient_le hL hc F hF hB hjets hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω hbD hMk ht x
        ((hmix x [] (Nat.zero_le _)).trans h₂) [] (Nat.zero_le _)
        (fun q hq ↦ (hmix x q (hq.trans (Nat.zero_le _))).trans h₁)).1
      have e : A [] t x = _ := congrArg Prod.fst (hjets.read t (Ioo_subset_Icc_self ht) x)
      rw [e] at hA
      have hU : ‖weightedMixedWord θ lam tau a b G v t x‖ ≤ H := by
        rw [weightedMixedWord_apply θ lam tau G v ht x, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mixedWordWeight_pos hl hτ v)]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (mixedWordWeight_le_one hl hτ hl₁ hτ₁ v)).trans
            ((norm_outgoingScaleVec_le hθ hθ₁ _).trans (hmix x v (by omega)))
      have hsq : (∑ i, weightedMixedWord θ lam tau a b G v t x i ^ 2) ≤ 6 * H ^ 2 := by
        calc
          _ ≤ ∑ _i : Fin 6, H ^ 2 := Finset.sum_le_sum fun i _ ↦
            sq_le_sq' (neg_le_of_abs_le ((norm_le_pi_norm _ i).trans hU))
              ((le_abs_self _).trans ((norm_le_pi_norm _ i).trans hU))
          _ = _ := by simp
      refine (disk_density_le_norm _ _).trans ?_
      calc
        _ ≤ 36 * outgoingCoefficientSize Λ C w₀ M * (6 * H ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hsq
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [integral_const, smul_eq_mul, outerTransverseVolume, mul_comm]
  have hlim : Tendsto (outgoingPrefixEnergy hε α ℓ δ γ θ lam tau a b l B G) (𝓝[>] a)
      (𝓝 (outgoingPrefixEnergy hε α ℓ δ γ θ lam tau a b l B G a)) :=
    (hEc a haI).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
  exact le_of_tendsto hlim hbound

end Evolution

end NLW
