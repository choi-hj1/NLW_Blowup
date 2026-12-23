module

public import NLW.Acoustic.OutwardFoliationEnergy
public import NLW.Acoustic.TimeLineOutwardContJetMul
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Higher-order weighted energy estimates on the time line

Lemma 6.5 and Theorem 3(ii), continuation across the light cone: the outward solution estimates one
additional derivative of an already regular solution at every order. The equation is differentiated
along Cartesian words. The commutators contain at most one derivative more than the word, so they
are absorbed by the energy for a large parameter in the exponential weight. The final estimate has
no loss of derivatives and its constant depends only on the bounds of the coefficients, the support
radius R and the parameter μ (it grows with R, e.g. like R^4 at order zero for dilated stationary
bumps).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial
local notation "D" => timeLineOutwardContWordDeriv

section Words

/-- The Cartesian words of length at most `m`. -/
@[expose] def outwardFoliationWords (m : ℕ) : Finset (List (Fin 4)) :=
  (Finset.range (m + 1)).biUnion fun n ↦
    (Finset.univ : Finset (Fin n → Fin 4)).image List.ofFn

theorem mem_outwardFoliationWords {m : ℕ} {l : List (Fin 4)} :
    l ∈ outwardFoliationWords m ↔ l.length ≤ m := by
  simp only [outwardFoliationWords, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨n, hn, f, rfl⟩
    rw [List.length_ofFn]
    omega
  · intro h
    exact ⟨l.length, Nat.lt_succ_of_le h, l.get, List.ofFn_get l⟩

theorem contDiff_outwardFoliation_word {n : ℕ} (l : List (Fin 4)) {f : ST → ℝ}
    (hf : ContDiff ℝ (n + l.length : ℕ) f) : ContDiff ℝ (n : ℕ) (D l f) :=
  contDiffOn_univ.mp (contDiffOn_timeLineOutwardContWordDeriv isOpen_univ l hf.contDiffOn)

theorem outwardFoliation_word_cons (i : Fin 4) (l : List (Fin 4)) (f : ST → ℝ) :
    D (i :: l) f = ∂ i (D l f) := by rfl

theorem outwardFoliation_word_nil (f : ST → ℝ) : D [] f = f := by rfl

theorem outwardFoliation_word_append (l l' : List (Fin 4)) (f : ST → ℝ) :
    D (l ++ l') f = D l (D l' f) := by exact List.foldr_append

theorem outwardFoliation_word_perm {l l' : List (Fin 4)} (h : l.Perm l') {f : ST → ℝ}
    (hf : ContDiff ℝ (l.length : ℕ) f) : D l f = D l' f :=
  funext fun z ↦ eqOn_timeLineOutwardContWordDeriv_perm isOpen_univ hf.contDiffOn h le_rfl
    (mem_univ z)

private theorem outwardFoliation_differentiableAt_word {l : List (Fin 4)} {f : ST → ℝ}
    (hf : ContDiff ℝ (l.length + 1 : ℕ) f) (z : ST) : DifferentiableAt ℝ (D l f) z :=
  (contDiff_outwardFoliation_word (n := 1) l
    (hf.of_le (by exact_mod_cast (show 1 + l.length ≤ l.length + 1 by omega)))).differentiable
      (by simp) z

private theorem outwardFoliation_partial_listSum {ι : Type*} (i : Fin 4) (T : List ι)
    {F : ι → ST → ℝ} {z : ST} (hF : ∀ t ∈ T, DifferentiableAt ℝ (F t) z) :
    DifferentiableAt ℝ (fun z ↦ (T.map fun t ↦ F t z).sum) z ∧
      ∂ i (fun z ↦ (T.map fun t ↦ F t z).sum) z = (T.map fun t ↦ ∂ i (F t) z).sum := by
  induction T with
  | nil => exact ⟨by simp, by simpa using outwardFoliation_partial_const (i := i) (z := z) 0⟩
  | cons t T ih =>
    obtain ⟨h₁, h₂⟩ := ih fun s hs ↦ hF s (List.mem_cons_of_mem _ hs)
    have h₃ := hF t List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ⟨h₃.add h₁, by rw [outwardFoliation_partial_add h₃ h₁, h₂]⟩

/-- The Leibniz rule along a word, with the undifferentiated coefficient
separated. The remaining terms carry fewer derivatives of the second factor. -/
theorem exists_outwardFoliation_leibniz (l : List (Fin 4)) :
    ∃ T : List (List (Fin 4) × List (Fin 4)),
      (∀ t ∈ T, t.1.length ≤ l.length ∧ t.2.length < l.length) ∧
      ∀ f u : ST → ℝ, ContDiff ℝ (l.length : ℕ) f → ContDiff ℝ (l.length : ℕ) u → ∀ z,
        D l (fun z ↦ f z * u z) z =
          f z * D l u z + (T.map fun t ↦ D t.1 f z * D t.2 u z).sum := by
  induction l with
  | nil => exact ⟨[], by simp, fun f u _ _ z ↦ by simp [outwardFoliation_word_nil]⟩
  | cons i l ih =>
    obtain ⟨T, hT, h⟩ := ih
    refine ⟨([i], l) :: (T.map (fun t ↦ (i :: t.1, t.2)) ++ T.map (fun t ↦ (t.1, i :: t.2))),
      ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.mem_append, List.mem_map] at ht
      rcases ht with rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · simp
      · have := hT s hs
        simp only [List.length_cons]
        omega
      · have := hT s hs
        simp only [List.length_cons]
        omega
    · intro f u hf hu z
      have hle : ((l.length : ℕ) : ℕ∞ω) ≤ ((i :: l).length : ℕ) := by
        exact_mod_cast (show l.length ≤ (i :: l).length by simp)
      have hf1 : ContDiff ℝ (l.length + 1 : ℕ) f := hf
      have hu1 : ContDiff ℝ (l.length + 1 : ℕ) u := hu
      have he : D l (fun z ↦ f z * u z) = fun z ↦ f z * D l u z +
          (T.map fun t ↦ D t.1 f z * D t.2 u z).sum :=
        funext (h f u (hf.of_le hle) (hu.of_le hle))
      have d₁ : DifferentiableAt ℝ f z :=
        hf1.differentiable (by simp) z
      have d₂ : DifferentiableAt ℝ (D l u) z := outwardFoliation_differentiableAt_word hu1 z
      have d₃ (t) (ht : t ∈ T) : DifferentiableAt ℝ (D t.1 f) z ∧
          DifferentiableAt ℝ (D t.2 u) z := by
        have := hT t ht
        exact ⟨outwardFoliation_differentiableAt_word
          (hf1.of_le (by exact_mod_cast (show t.1.length + 1 ≤ l.length + 1 by omega))) z,
          outwardFoliation_differentiableAt_word
          (hu1.of_le (by exact_mod_cast (show t.2.length + 1 ≤ l.length + 1 by omega))) z⟩
      obtain ⟨d₄, h₄⟩ := outwardFoliation_partial_listSum i T
        (F := fun t z ↦ D t.1 f z * D t.2 u z) (z := z) fun t ht ↦ (d₃ t ht).1.mul (d₃ t ht).2
      rw [outwardFoliation_word_cons, he,
        outwardFoliation_partial_add (f := fun z ↦ f z * D l u z) (d₁.mul d₂) d₄, h₄,
        outwardFoliation_partial_mul d₁ d₂, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append, List.map_map, List.map_map]
      have h₅ : (T.map fun t ↦ ∂ i (fun z ↦ D t.1 f z * D t.2 u z) z) =
          T.map fun t ↦ ∂ i (D t.1 f) z * D t.2 u z + D t.1 f z * ∂ i (D t.2 u) z :=
        List.map_congr_left fun t ht ↦ outwardFoliation_partial_mul (d₃ t ht).1 (d₃ t ht).2
      rw [h₅, List.sum_map_add]
      simp only [outwardFoliation_word_cons, outwardFoliation_word_nil, Function.comp_def]
      ring

theorem outwardFoliation_word_sum {ι : Type*} (s : Finset ι) (l : List (Fin 4))
    {f : ι → ST → ℝ} (hf : ∀ j ∈ s, ContDiff ℝ (l.length : ℕ) (f j)) :
    D l (fun z ↦ ∑ j ∈ s, f j z) = fun z ↦ ∑ j ∈ s, D l (f j) z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hle : ((l.length : ℕ) : ℕ∞ω) ≤ ((i :: l).length : ℕ) := by
      exact_mod_cast (show l.length ≤ (i :: l).length by simp)
    rw [outwardFoliation_word_cons, ih fun j hj ↦ (hf j hj).of_le hle]
    funext z
    exact outwardFoliation_partial_sum s fun j hj ↦
      outwardFoliation_differentiableAt_word (hf j hj) z

theorem outwardFoliation_word_add (l : List (Fin 4)) {f g : ST → ℝ}
    (hf : ContDiff ℝ (l.length : ℕ) f) (hg : ContDiff ℝ (l.length : ℕ) g) :
    D l (fun z ↦ f z + g z) = fun z ↦ D l f z + D l g z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hle : ((l.length : ℕ) : ℕ∞ω) ≤ ((i :: l).length : ℕ) := by
      exact_mod_cast (show l.length ≤ (i :: l).length by simp)
    rw [outwardFoliation_word_cons, ih (hf.of_le hle) (hg.of_le hle)]
    funext z
    exact outwardFoliation_partial_add (outwardFoliation_differentiableAt_word hf z)
      (outwardFoliation_differentiableAt_word hg z)

/-- Words depend only on the germ. -/
theorem outwardFoliation_word_congr (l : List (Fin 4)) {f g : ST → ℝ} {z : ST}
    (h : f =ᶠ[𝓝 z] g) : D l f =ᶠ[𝓝 z] D l g := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    filter_upwards [ih.eventually_nhds] with x hx
    have hx' : D l f =ᶠ[𝓝 x] D l g := hx
    rw [outwardFoliation_word_cons, outwardFoliation_word_cons, spacetimeBasisPartial,
      spacetimeBasisPartial, hx'.fderiv_eq]

theorem outwardFoliation_word_zero (l : List (Fin 4)) : D l (fun _ : ST ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [outwardFoliation_word_cons, ih]
    funext z
    exact outwardFoliation_partial_const 0

end Words

section Commutator

private theorem outwardFoliation_listSum_le {l : List (Fin 4)}
    {T : List (List (Fin 4) × List (Fin 4))} {f u : ST → ℝ} {z : ST} {M S : ℝ} (hM : 0 ≤ M)
    (hT : ∀ t ∈ T, t.1.length ≤ l.length ∧ t.2.length < l.length)
    (hf : ∀ v : List (Fin 4), v.length ≤ l.length → |D v f z| ≤ M)
    (hu : ∀ v : List (Fin 4), v.length < l.length → |D v u z| ≤ S) :
    |(T.map fun t ↦ D t.1 f z * D t.2 u z).sum| ≤ T.length * (M * S) := by
  induction T with
  | nil => simp
  | cons t T ih =>
    have h₁ := ih fun s hs ↦ hT s (List.mem_cons_of_mem _ hs)
    have h₂ := hT t List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
    rw [abs_mul]
    exact mul_le_mul (hf _ h₂.1) (hu _ h₂.2) (abs_nonneg _) hM

/-- The commutator of a word with the operator contains at most one derivative
more than the word. -/
theorem exists_outwardFoliation_commutator (l : List (Fin 4)) :
    ∃ K ≥ (0 : ℝ), ∀ (a : Fin 4 → Fin 4 → ST → ℝ) (b : Fin 4 → ST → ℝ) (c u : ST → ℝ) (z : ST)
      (M : ℝ), 0 ≤ M → (∀ i j, ContDiff ℝ (l.length : ℕ) (a i j)) →
      (∀ i, ContDiff ℝ (l.length : ℕ) (b i)) → ContDiff ℝ (l.length : ℕ) c →
      ContDiff ℝ (l.length + 2 : ℕ) u →
      (∀ v : List (Fin 4), v.length ≤ l.length →
        (∀ i j, |D v (a i j) z| ≤ M) ∧ (∀ i, |D v (b i) z| ≤ M) ∧ |D v c z| ≤ M) →
      |D l (outwardFoliationOperator a b c u) z - outwardFoliationOperator a b c (D l u) z| ≤
        K * M * ∑ v ∈ outwardFoliationWords (l.length + 1), |D v u z| := by
  obtain ⟨T, hT, hleib⟩ := exists_outwardFoliation_leibniz l
  refine ⟨21 * T.length, by positivity, fun a b c u z M hM ha hb hc hu hbd ↦ ?_⟩
  set S := ∑ v ∈ outwardFoliationWords (l.length + 1), |D v u z| with hS
  have hword (v : List (Fin 4)) (hv : v.length ≤ l.length + 1) : |D v u z| ≤ S :=
    Finset.single_le_sum (f := fun v ↦ |D v u z|) (fun _ _ ↦ abs_nonneg _)
      (mem_outwardFoliationWords.mpr hv)
  have hu₂ (i j) : ContDiff ℝ (l.length : ℕ) (∂ i (∂ j u)) :=
    contDiff_outwardFoliation_word [i, j] hu
  have hu₁ (i) : ContDiff ℝ (l.length : ℕ) (∂ i u) :=
    contDiff_outwardFoliation_word [i]
      (hu.of_le (by exact_mod_cast (show l.length + 1 ≤ l.length + 2 by omega)))
  have hu₀ : ContDiff ℝ (l.length : ℕ) u :=
    hu.of_le (by exact_mod_cast (show l.length ≤ l.length + 2 by omega))
  have t₂ (i j) : ContDiff ℝ (l.length : ℕ) fun z ↦ a i j z * ∂ i (∂ j u) z :=
    (ha i j).mul (hu₂ i j)
  have t₁ (i) : ContDiff ℝ (l.length : ℕ) fun z ↦ b i z * ∂ i u z := (hb i).mul (hu₁ i)
  have t₀ : ContDiff ℝ (l.length : ℕ) fun z ↦ c z * u z := hc.mul hu₀
  have s₂ (i) : ContDiff ℝ (l.length : ℕ) fun z ↦ ∑ j, a i j z * ∂ i (∂ j u) z :=
    ContDiff.sum fun j _ ↦ t₂ i j
  have s₂' : ContDiff ℝ (l.length : ℕ) fun z ↦ ∑ i, ∑ j, a i j z * ∂ i (∂ j u) z :=
    ContDiff.sum fun i _ ↦ s₂ i
  have s₁ : ContDiff ℝ (l.length : ℕ) fun z ↦ ∑ i, b i z * ∂ i u z :=
    ContDiff.sum fun i _ ↦ t₁ i
  have hop : D l (outwardFoliationOperator a b c u) z =
      (∑ i, ∑ j, D l (fun z ↦ a i j z * ∂ i (∂ j u) z) z) +
        (∑ i, D l (fun z ↦ b i z * ∂ i u z) z) + D l (fun z ↦ c z * u z) z := by
    have h : outwardFoliationOperator a b c u = fun z ↦
        ((∑ i, ∑ j, a i j z * ∂ i (∂ j u) z) + ∑ i, b i z * ∂ i u z) + c z * u z := rfl
    rw [h, outwardFoliation_word_add l (s₂'.add s₁) t₀, outwardFoliation_word_add l s₂' s₁,
      outwardFoliation_word_sum _ l fun i _ ↦ s₂ i, outwardFoliation_word_sum _ l fun i _ ↦ t₁ i]
    simp only [outwardFoliation_word_sum _ l fun j _ ↦ t₂ _ j]
  have c₂ (i j) : D l (∂ i (∂ j u)) = ∂ i (∂ j (D l u)) := by
    have hp : (l ++ [i, j]).Perm ([i, j] ++ l) := List.perm_append_comm
    have h := outwardFoliation_word_perm hp (f := u) (by simpa using hu)
    rw [outwardFoliation_word_append, outwardFoliation_word_append] at h
    exact h
  have c₁ (i) : D l (∂ i u) = ∂ i (D l u) := by
    have hp : (l ++ [i]).Perm ([i] ++ l) := List.perm_append_comm
    have h := outwardFoliation_word_perm hp (f := u) (by
      simpa using hu.of_le (by exact_mod_cast (show l.length + 1 ≤ l.length + 2 by omega)))
    rw [outwardFoliation_word_append, outwardFoliation_word_append] at h
    exact h
  set X := T.length * (M * S) with hX
  have e₂ (i j) : |D l (fun z ↦ a i j z * ∂ i (∂ j u) z) z - a i j z * ∂ i (∂ j (D l u)) z| ≤
      X := by
    rw [hleib _ _ (ha i j) (hu₂ i j), c₂, add_sub_cancel_left]
    refine outwardFoliation_listSum_le hM hT (fun v hv ↦ (hbd v hv).1 i j) fun v hv ↦ ?_
    have h := hword (v ++ [i, j]) (by simp; omega)
    rwa [outwardFoliation_word_append] at h
  have e₁ (i) : |D l (fun z ↦ b i z * ∂ i u z) z - b i z * ∂ i (D l u) z| ≤ X := by
    rw [hleib _ _ (hb i) (hu₁ i), c₁, add_sub_cancel_left]
    refine outwardFoliation_listSum_le hM hT (fun v hv ↦ (hbd v hv).2.1 i) fun v hv ↦ ?_
    have h := hword (v ++ [i]) (by simp; omega)
    rwa [outwardFoliation_word_append] at h
  have e₀ : |D l (fun z ↦ c z * u z) z - c z * D l u z| ≤ X := by
    rw [hleib _ _ hc hu₀, add_sub_cancel_left]
    exact outwardFoliation_listSum_le hM hT (fun v hv ↦ (hbd v hv).2.2) fun v hv ↦
      hword v (by omega)
  have hsum {f : Fin 4 → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ 4 * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
    simp
  have hdiff : D l (outwardFoliationOperator a b c u) z -
      outwardFoliationOperator a b c (D l u) z =
      (∑ i, ∑ j, (D l (fun z ↦ a i j z * ∂ i (∂ j u) z) z - a i j z * ∂ i (∂ j (D l u)) z)) +
        (∑ i, (D l (fun z ↦ b i z * ∂ i u z) z - b i z * ∂ i (D l u) z)) +
          (D l (fun z ↦ c z * u z) z - c z * D l u z) := by
    rw [hop, outwardFoliationOperator]
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have h₁ := hsum fun i ↦ hsum fun j ↦ e₂ i j
  have h₂ := hsum e₁
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) e₀)).trans_eq
    ?_
  rw [hX]
  ring

end Commutator

section Estimate

private theorem integrable_outwardFoliation_weighted {ε l R : ℝ} {χ : ℝ → ℝ} (hε : ε ≠ 0)
    (hR : 0 ≤ R) (hχ : Continuous χ) (hχR : ∀ r, R ^ 2 ≤ r → χ r = 0) {f : ST → ℝ}
    (hf : Continuous f) (hfb : ∃ B, ∀ z : ST, ‖z.2‖ ≤ R → |f z| ≤ B) :
    Integrable fun z : ST ↦
      outwardFoliationTimeWeight ε z.1 * outwardFoliationSpaceWeight l χ z.2 * f z := by
  obtain ⟨A, hA⟩ := hfb
  have hr : Continuous fun y : Space ↦ ‖y‖ ^ 2 := by fun_prop
  have h₁ : Continuous (outwardFoliationSpaceWeight l χ) :=
    (Real.continuous_exp.comp (continuous_const.mul hr).neg).mul (hχ.comp hr)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
    h₁.continuousOn
  have hκ : Continuous (outwardFoliationTimeWeight ε) :=
    (contDiff_outwardFoliationTimeWeight ε (n := 0)).continuous
  refine integrable_of_outwardFoliationTimeWeight (R := R) (B := |B| * |A|) hε
    (((hκ.comp continuous_fst).mul (h₁.comp continuous_snd)).mul hf).aestronglyMeasurable
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have h₂ : |outwardFoliationSpaceWeight l χ z.2| ≤ |B| :=
      (hB z.2 (by simpa using hz)).trans (le_abs_self B)
    rw [abs_mul, abs_mul, abs_of_pos (outwardFoliationTimeWeight_pos ε z.1)]
    calc _ ≤ outwardFoliationTimeWeight ε z.1 * |B| * |A| :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₂ (outwardFoliationTimeWeight_pos ε z.1).le)
            ((hA z hz).trans (le_abs_self A)) (abs_nonneg _)
            (mul_nonneg (outwardFoliationTimeWeight_pos ε z.1).le (abs_nonneg _))
      _ = _ := by ring
  · have : χ (‖z.2‖ ^ 2) = 0 := hχR _ (pow_le_pow_left₀ hR hz.le 2)
    rw [outwardFoliationSpaceWeight, this]
    ring

private theorem outwardFoliation_square_split {x g T S N : ℝ} {B : ℝ}
    (h : |g - x| ≤ B * T) (hT : T ^ 2 ≤ N * S) :
    x ^ 2 ≤ 2 * g ^ 2 + 2 * B ^ 2 * N * S := by
  have h₁ : (g - x) ^ 2 ≤ (B * T) ^ 2 := by
    rw [← sq_abs (g - x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h₂ : (B * T) ^ 2 ≤ B ^ 2 * (N * S) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hT (sq_nonneg _)
  nlinarith [sq_nonneg (g - x + g)]

private theorem outwardFoliation_absorb {C₀ Q W W' ET ZT YT : ℝ} (hC₀ : 0 ≤ C₀) (hQ : 0 ≤ Q)
    (hW : 0 ≤ W) (hW' : 0 ≤ W') (hET : 0 ≤ ET) (hZT : 0 ≤ ZT)
    (h : (C₀ * (2 + W * (Q * W')) + 1) * ET ≤ C₀ * (ET + (2 * ZT + W * (Q * YT))))
    (hYT : YT ≤ W' * ET) : ET ≤ C₀ * (2 + W * (Q * W')) * ZT := by
  have h₁ : C₀ * (W * (Q * YT)) ≤ C₀ * (W * (Q * (W' * ET))) := by gcongr
  have h₄ : 0 ≤ C₀ * ET + C₀ * (W * (Q * W')) * ZT := by positivity
  linarith

private theorem outwardFoliation_unweight{κ f c lam r r₀ : ℝ} (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hc : 0 ≤ c) (hr : r₀ ≤ r → c = 0) (hf : 0 ≤ f) :
    κ * c * f ≤ Real.exp (lam * r₀) * (κ * (Real.exp (-(lam * r)) * c) * f) := by
  rcases le_or_gt r₀ r with h | h
  · rw [hr h]; simp
  · have h₁ : 1 ≤ Real.exp (lam * r₀) * Real.exp (-(lam * r)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc κ * c * f ≤ (Real.exp (lam * r₀) * Real.exp (-(lam * r))) * (κ * c * f) :=
          le_mul_of_one_le_left (by positivity) h₁
      _ = _ := by ring

/-- Lemma 6.5 and Theorem 3(ii), continuation across the light cone: the weighted estimate at order
`m + 1` for the outward problem with zero data, from the source at order `m`. The constant depends
on the order, on the bounds of the coefficients, on the support radius `R` and on the spacelike
constant `μ`, but neither on the time weight nor on the cutoff at the outer sphere. -/
theorem exists_outwardFoliation_higher_energy (m : ℕ) {M R μ : ℝ} (hM : 1 ≤ M) (hR : 0 < R)
    (hμ : 0 < μ) :
    ∃ C ≥ (0 : ℝ), ∀ (a : Fin 4 → Fin 4 → ST → ℝ) (b : Fin 4 → ST → ℝ) (c : ST → ℝ) (s : ℝ),
      (∀ i j, ContDiff ℝ ∞ (a i j)) → (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
      (∀ i j z, a i j z = a j i z) → (∀ i j, OutwardFoliationTame R (a i j)) →
      (∀ z : ST, s ≤ ‖z.2‖ → ‖z.2‖ ≤ R →
        (∀ v : List (Fin 4), v.length ≤ max m 1 →
          (∀ i j, |D v (a i j) z| ≤ M) ∧ (∀ i, |D v (b i) z| ≤ M) ∧ |D v c z| ≤ M) ∧
        (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * outwardFoliationCovector j z ≤ -μ) ∧
        ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
          2 * (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * p j) ^ 2 -
            (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * outwardFoliationCovector j z) *
              ∑ i, ∑ j, a i j z * p i * p j) →
      ∀ (ε : ℝ) (χ : ℝ → ℝ), 0 < ε → ε ≤ 1 → ContDiff ℝ 1 χ → (∀ r, 0 ≤ χ r) →
      (∀ r, deriv χ r ≤ 0) → (∀ r, R ^ 2 ≤ r → χ r = 0) →
      ∀ u g : ST → ℝ, ContDiff ℝ (m + 2 : ℕ) u → ContDiff ℝ (m : ℕ) g →
      (∀ v : List (Fin 4), v.length ≤ m + 2 → ∃ B, ∀ z : ST, ‖z.2‖ ≤ R → |D v u z| ≤ B) →
      (∀ v : List (Fin 4), v.length ≤ m → ∃ B, ∀ z : ST, ‖z.2‖ ≤ R → |D v g z| ≤ B) →
      (∀ z : ST, ‖z.2‖ < s → u z = 0) →
      (∀ z : ST, ‖z.2‖ < R → outwardFoliationOperator a b c u z = g z) →
      ∀ v : List (Fin 4), v.length ≤ m + 1 →
        ∫ z : ST, outwardFoliationTimeWeight ε z.1 * χ (‖z.2‖ ^ 2) * D v u z ^ 2 ≤
          C * ∑ l ∈ outwardFoliationWords m,
            ∫ z : ST, outwardFoliationTimeWeight ε z.1 * χ (‖z.2‖ ^ 2) * D l g z ^ 2 := by
  obtain ⟨C₀, hC₀, hen⟩ := exists_outwardFoliation_energy_inequality hM hR
  choose K hK0 hK using exists_outwardFoliation_commutator
  let W := outwardFoliationWords m
  let W' := outwardFoliationWords (m + 1)
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let K₁ : ℝ := ∑ l ∈ W, K l
  have hK₁ (l) (hl : l ∈ W) : K l ≤ K₁ := Finset.single_le_sum (fun l _ ↦ hK0 l) hl
  have hK₁0 : 0 ≤ K₁ := Finset.sum_nonneg fun l _ ↦ hK0 l
  let Q : ℝ := 2 * (K₁ * M) ^ 2 * W'.card
  have hQ : 0 ≤ Q := by positivity
  let C₁ : ℝ := C₀ * (2 + W.card * (Q * W'.card))
  have hC₁ : 0 ≤ C₁ := by positivity
  let lam : ℝ := (C₁ + 1) / μ
  have hlam : 0 ≤ lam := by positivity
  have hlamμ : lam * μ = C₁ + 1 := div_mul_cancel₀ _ hμ.ne'
  refine ⟨Real.exp (lam * R ^ 2) * C₁, by positivity, ?_⟩
  intro a b c s ha hb hc hsymm hat hreg ε χ hε hε₁ hχ hχ0 hχd hχR u g hu hg hub hgb hu0 hug v hv
  have hinf (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  let Φ : ST → ℝ := fun z ↦
    outwardFoliationTimeWeight ε z.1 * outwardFoliationSpaceWeight lam χ z.2
  have hΦ0 (z : ST) : 0 ≤ Φ z := mul_nonneg (outwardFoliationTimeWeight_pos _ _).le
    (mul_nonneg (Real.exp_pos _).le (hχ0 _))
  have hcu (v : List (Fin 4)) (hv : v.length ≤ m + 2) : Continuous (D v u) :=
    (contDiff_outwardFoliation_word (n := 0) v
      (hu.of_le (by exact_mod_cast (show 0 + v.length ≤ m + 2 by omega)))).continuous
  have hcg (v : List (Fin 4)) (hv : v.length ≤ m) : Continuous (D v g) :=
    (contDiff_outwardFoliation_word (n := 0) v
      (hg.of_le (by exact_mod_cast (show 0 + v.length ≤ m by omega)))).continuous
  have hsq {f : ST → ℝ} (hf : ∃ B, ∀ z : ST, ‖z.2‖ ≤ R → |f z| ≤ B) :
      ∃ B, ∀ z : ST, ‖z.2‖ ≤ R → |f z ^ 2| ≤ B := by
    obtain ⟨B, hB⟩ := hf
    refine ⟨B ^ 2, fun z hz ↦ ?_⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB z hz) 2
  have hiu (r : ℝ) (v : List (Fin 4)) (hv : v.length ≤ m + 2) : Integrable fun z : ST ↦
      outwardFoliationTimeWeight ε z.1 * outwardFoliationSpaceWeight r χ z.2 * D v u z ^ 2 :=
    integrable_outwardFoliation_weighted (f := fun z ↦ D v u z ^ 2) hε.ne' hR.le hχ.continuous hχR
      ((hcu v hv).pow 2) (hsq (hub v hv))
  have hig (r : ℝ) (v : List (Fin 4)) (hv : v.length ≤ m) : Integrable fun z : ST ↦
      outwardFoliationTimeWeight ε z.1 * outwardFoliationSpaceWeight r χ z.2 * D v g z ^ 2 :=
    integrable_outwardFoliation_weighted (f := fun z ↦ D v g z ^ 2) hε.ne' hR.le hχ.continuous hχR
      ((hcg v hv).pow 2) (hsq (hgb v hv))
  let Y (v : List (Fin 4)) : ℝ := ∫ z, Φ z * D v u z ^ 2
  let Z (l : List (Fin 4)) : ℝ := ∫ z, Φ z * D l g z ^ 2
  let E (l : List (Fin 4)) : ℝ := ∫ z, Φ z * outwardFoliationDensity (D l u) z
  have hY0 (v) : 0 ≤ Y v := integral_nonneg fun z ↦ mul_nonneg (hΦ0 z) (sq_nonneg _)
  have hZ0 (v) : 0 ≤ Z v := integral_nonneg fun z ↦ mul_nonneg (hΦ0 z) (sq_nonneg _)
  have hE0 (v) : 0 ≤ E v := integral_nonneg fun z ↦
    mul_nonneg (hΦ0 z) (outwardFoliationDensity_nonneg _ _)
  have hEeq (l) (hl : l ∈ W) : E l = Y l + ∑ i, Y (i :: l) := by
    have hl' : l.length ≤ m := mem_outwardFoliationWords.mp hl
    change ∫ z, Φ z * (D l u z ^ 2 + ∑ i, D (i :: l) u z ^ 2) = _
    simp only [mul_add, Finset.mul_sum]
    have k₁ : Integrable fun z ↦ Φ z * D l u z ^ 2 := hiu lam l (by omega)
    have k₂ (i : Fin 4) : Integrable fun z ↦ Φ z * D (i :: l) u z ^ 2 :=
      hiu lam (i :: l) (by simp only [List.length_cons]; omega)
    rw [integral_add k₁ (integrable_finsetSum _ fun i _ ↦ k₂ i),
      integral_finsetSum _ fun i _ ↦ k₂ i]
  set ET := ∑ l ∈ W, E l with hET
  set ZT := ∑ l ∈ W, Z l with hZT
  have hET0 : 0 ≤ ET := Finset.sum_nonneg fun l _ ↦ hE0 l
  have hZT0 : 0 ≤ ZT := Finset.sum_nonneg fun l _ ↦ hZ0 l
  have hYE (v : List (Fin 4)) (hv : v.length ≤ m + 1) : Y v ≤ ET := by
    rcases v with _ | ⟨i, l⟩
    · have hl : ([] : List (Fin 4)) ∈ W := mem_outwardFoliationWords.mpr (by simp)
      refine le_trans ?_ (Finset.single_le_sum (fun l _ ↦ hE0 l) hl)
      rw [hEeq _ hl]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hY0 _)
    · have hl : l ∈ W := mem_outwardFoliationWords.mpr (by simpa using hv)
      refine le_trans ?_ (Finset.single_le_sum (fun l _ ↦ hE0 l) hl)
      rw [hEeq _ hl]
      exact (Finset.single_le_sum (f := fun i ↦ Y (i :: l)) (fun i _ ↦ hY0 _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (hY0 _))
  -- the energy inequality for each word
  have hword (l) (hl : l ∈ W) : lam * μ * E l ≤ C₀ * (E l + (2 * Z l + Q * ∑ v ∈ W', Y v)) := by
    have hl' : l.length ≤ m := mem_outwardFoliationWords.mp hl
    let F : ST → ℝ := fun z ↦ 2 * D l g z ^ 2 + Q * ∑ v ∈ W', D v u z ^ 2
    have hv' (v) (hv : v ∈ W') : v.length ≤ m + 2 :=
      (mem_outwardFoliationWords.mp hv).trans (by omega)
    have hF : Continuous F := (continuous_const.mul ((hcg l hl').pow 2)).add
      (continuous_const.mul (continuous_finsetSum _ fun v hv ↦ (hcu v (hv' v hv)).pow 2))
    have hF0 (z) : 0 ≤ F z := add_nonneg (by positivity)
      (mul_nonneg hQ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hFb : ∃ B, ∀ z : ST, ‖z.2‖ ≤ R → |F z| ≤ B := by
      obtain ⟨B₁, hB₁⟩ := hsq (hgb l hl')
      choose B₂ hB₂ using fun v : W' ↦ hsq (hub v.1 (hv' v.1 v.2))
      refine ⟨2 * B₁ + Q * ∑ v : W', B₂ v, fun z hz ↦ ?_⟩
      rw [abs_of_nonneg (hF0 z)]
      refine add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB₁ z hz)) two_pos.le)
        (mul_le_mul_of_nonneg_left ?_ hQ)
      rw [← Finset.sum_coe_sort W' fun v ↦ D v u z ^ 2]
      exact Finset.sum_le_sum fun v _ ↦ (le_abs_self _).trans (hB₂ v z hz)
    have htame (v : List (Fin 4)) (hv : v.length ≤ m + 1) : OutwardFoliationTame R (D v u) := by
      refine ⟨contDiff_outwardFoliation_word (n := 1) v
        (hu.of_le (by exact_mod_cast (show 1 + v.length ≤ m + 2 by omega))), ?_⟩
      obtain ⟨B₁, hB₁⟩ := hub v (by omega)
      choose B₂ hB₂ using fun i : Fin 4 ↦ hub (i :: v) (by simp only [List.length_cons]; omega)
      refine ⟨|B₁| + ∑ i, |B₂ i|, fun z hz ↦ ⟨(hB₁ z hz).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))), fun i ↦ ?_⟩⟩
      exact (hB₂ i z hz).trans ((le_abs_self _).trans ((Finset.single_le_sum
        (f := fun i ↦ |B₂ i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left (abs_nonneg _))))
    have h := hen a b c s μ hμ.le hat hsymm (fun z hz₁ hz₂ ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := hreg z hz₁ hz₂
      exact ⟨fun i j ↦ ⟨(h₁ [] (by simp)).1 i j, fun k ↦ (h₁ [k] (by simp)).1 i j⟩,
        (h₁ [] (by simp)).2.1, (h₁ [] (by simp)).2.2, h₂, h₃⟩)
      ε lam χ hε hε₁ hlam hχ hχ0 hχd hχR (D l u)
      (contDiff_outwardFoliation_word (n := 2) l
        (hu.of_le (by exact_mod_cast (show 2 + l.length ≤ m + 2 by omega))))
      (htame l (by omega)) (fun i ↦ htame (i :: l) (by simp only [List.length_cons]; omega))
      (fun z hz ↦ by
        have h₀ : u =ᶠ[𝓝 z] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hz] with y hy
          exact hu0 y hy
        rw [(outwardFoliation_word_congr l h₀).eq_of_nhds, outwardFoliation_word_zero])
      F hF hFb (fun z hz₁ hz₂ ↦ by
        have hcomm := hK l a b c u z M hM0
          (fun i j ↦ (ha i j).of_le (hinf _)) (fun i ↦ (hb i).of_le (hinf _)) (hc.of_le (hinf _))
          (hu.of_le (by exact_mod_cast (show l.length + 2 ≤ m + 2 by omega)))
          (fun v hv ↦ (hreg z hz₁ hz₂.le).1 v (by omega))
        have hloc : outwardFoliationOperator a b c u =ᶠ[𝓝 z] g := by
          filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hz₂] with y hy
          exact hug y hy
        rw [(outwardFoliation_word_congr l hloc).eq_of_nhds] at hcomm
        have hsub : ∑ v ∈ outwardFoliationWords (l.length + 1), |D v u z| ≤
            ∑ v ∈ W', |D v u z| :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ mem_outwardFoliationWords.mpr
            ((mem_outwardFoliationWords.mp hv).trans (by omega))) fun _ _ _ ↦ abs_nonneg _
        have hS0 : 0 ≤ ∑ v ∈ W', |D v u z| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hT := hcomm.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hK₁ l hl) hM0) hsub
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hK₁0 hM0))
        have hcs : (∑ v ∈ W', |D v u z|) ^ 2 ≤ W'.card * ∑ v ∈ W', D v u z ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq W' (fun _ ↦ (1 : ℝ)) fun v ↦ |D v u z|
          simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using h
        exact outwardFoliation_square_split hT hcs)
      hF0
    refine h.trans_eq (congrArg (fun x ↦ C₀ * (E l + x)) ?_)
    have hsplit : (fun z ↦ Φ z * F z) = fun z ↦ 2 * (Φ z * D l g z ^ 2) +
        Q * ∑ v ∈ W', Φ z * D v u z ^ 2 := by
      funext z
      simp only [F]
      rw [mul_add, ← Finset.mul_sum]
      ring
    have k₂ (v) (hv : v ∈ W') : Integrable fun z ↦ Φ z * D v u z ^ 2 := hiu lam v (hv' v hv)
    have i₁ : Integrable fun z ↦ 2 * (Φ z * D l g z ^ 2) := (hig lam l hl').const_mul 2
    have i₂ : Integrable fun z ↦ Q * ∑ v ∈ W', Φ z * D v u z ^ 2 :=
      (integrable_finsetSum W' k₂).const_mul Q
    calc ∫ z, Φ z * F z = ∫ z, (2 * (Φ z * D l g z ^ 2) + Q * ∑ v ∈ W', Φ z * D v u z ^ 2) := by
          rw [hsplit]
      _ = (∫ z, 2 * (Φ z * D l g z ^ 2)) + ∫ z, Q * ∑ v ∈ W', Φ z * D v u z ^ 2 :=
          integral_add i₁ i₂
      _ = 2 * Z l + Q * ∑ v ∈ W', Y v := by
          rw [integral_const_mul, integral_const_mul,
            integral_finsetSum W' k₂]
  -- absorption
  have hYT : ∑ v ∈ W', Y v ≤ W'.card * ET := by
    refine (Finset.sum_le_card_nsmul W' _ ET fun v hv ↦
      hYE v (mem_outwardFoliationWords.mp hv)).trans_eq (nsmul_eq_mul _ _)
  have habs : ET ≤ C₁ * ZT := by
    have h := Finset.sum_le_sum hword
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hlamμ] at h
    exact outwardFoliation_absorb hC₀ hQ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hET0 hZT0 h hYT
  -- removing the exponential weight
  have hSW (y : Space) : outwardFoliationSpaceWeight 0 χ y = χ (‖y‖ ^ 2) := by
    simp [outwardFoliationSpaceWeight]
  have j₁ := hiu 0 v (by omega)
  simp only [hSW] at j₁
  have hleft : ∫ z : ST, outwardFoliationTimeWeight ε z.1 * χ (‖z.2‖ ^ 2) * D v u z ^ 2 ≤
      Real.exp (lam * R ^ 2) * Y v := by
    rw [← integral_const_mul]
    refine integral_mono j₁ ((hiu lam v (by omega)).const_mul _) fun z ↦ ?_
    have h := outwardFoliation_unweight (κ := outwardFoliationTimeWeight ε z.1)
      (f := D v u z ^ 2) (r := ‖z.2‖ ^ 2) (r₀ := R ^ 2) hlam (outwardFoliationTimeWeight_pos _ _).le
      (hχ0 (‖z.2‖ ^ 2)) (hχR (‖z.2‖ ^ 2)) (sq_nonneg _)
    exact h
  have hright (l) (hl : l ∈ W) : Z l ≤
      ∫ z : ST, outwardFoliationTimeWeight ε z.1 * χ (‖z.2‖ ^ 2) * D l g z ^ 2 := by
    have hl' : l.length ≤ m := mem_outwardFoliationWords.mp hl
    have j₂ := hig 0 l hl'
    simp only [hSW] at j₂
    refine integral_mono (hig lam l hl') j₂ fun z ↦ ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (outwardFoliationTimeWeight_pos _ _).le) (sq_nonneg _)
    exact mul_le_of_le_one_left (hχ0 _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  refine hleft.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hYE v hv).trans (habs.trans ?_)) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hright) hC₁

end Estimate

end NLW
