module

public import NLW.Acoustic.SeedInnerBounded
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families of the algebra with explicit bounds

Proposition 4.3. A family which belongs to the algebra and has the bounds of `SeedInnerBounded`,
with the rules of calculation. The scaled rotations in all planes and the time derivative are
bounded by the words of one more order: the sequence `C n` is replaced by `C (n + 1)`. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "MixedLetter" => AcousticMixedLetter
local notation "Plane" => Fin 3 × Fin 3
local notation "ω" => mixedWordWeight

namespace SeedTaperAtlas

variable {ι K : Type*}

/-- The rotation in the plane with the opposite orientation. -/
theorem seedInner_rot_swap (A : SeedTaperAtlas ι K) (F : K → Lift → ℝ) (a b : Fin 3) (k : K) (q : Lift) :
    A.rot (b, a) F k q = -A.rot (a, b) F k q := by
  have h : A.frame (b, a) k q = -A.frame (a, b) k q := by
    change frameProjection _ (_ - _) = -frameProjection _ (_ - _)
    rw [← frameProjectionCLM_apply, ← frameProjectionCLM_apply, ← map_neg, neg_sub]
  change fderiv ℝ (F k) q ((0, A.eps (A.base k) • A.frame (b, a) k q), A.shear • A.frame (b, a) k q) =
    -fderiv ℝ (F k) q ((0, A.eps (A.base k) • A.frame (a, b) k q), A.shear • A.frame (a, b) k q)
  rw [h, ← map_neg]
  congr 1
  refine Prod.ext (Prod.ext neg_zero.symm ?_) ?_
  · exact smul_neg _ _
  · exact smul_neg _ _

/-- A family of the algebra with the bounds `C` over the radii in `𝓡`. -/
@[expose] def SeedInnerControlled (A : SeedTaperAtlas ι K) (𝓡 : Set ℝ) (C : ℕ → ℝ) (F : K → Lift → ℝ) : Prop :=
  A.Good F ∧ A.SeedInnerBounded 𝓡 C F

variable {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ} {𝓡 : Set ℝ} {C C' : ℕ → ℝ}

namespace SeedInnerControlled

theorem mono (h : A.SeedInnerControlled 𝓡 C F) (hC : ∀ n, C n ≤ C' n) : A.SeedInnerControlled 𝓡 C' F :=
  ⟨h.1, h.2.mono hC⟩

theorem subset (h : A.SeedInnerControlled 𝓡 C F) {𝓡' : Set ℝ} (hs : 𝓡' ⊆ 𝓡) : A.SeedInnerControlled 𝓡' C F :=
  ⟨h.1, h.2.subset hs⟩

theorem congr (h : A.SeedInnerControlled 𝓡 C F) (he : ∀ k, EqOn (G k) (F k) (A.dom k)) : A.SeedInnerControlled 𝓡 C G :=
  ⟨h.1.congr he, h.2.congr he⟩

theorem const (c : ℝ) : A.SeedInnerControlled 𝓡 (fun _ ↦ |c|) fun _ _ ↦ c := ⟨Good.const A c, .const c⟩

theorem add (h : A.SeedInnerControlled 𝓡 C F) (h' : A.SeedInnerControlled 𝓡 C' G) :
    A.SeedInnerControlled 𝓡 (fun n ↦ C n + C' n) fun k q ↦ F k q + G k q := ⟨h.1.add h'.1, h.2.add h'.2 h.1 h'.1⟩

theorem sub (h : A.SeedInnerControlled 𝓡 C F) (h' : A.SeedInnerControlled 𝓡 C' G) :
    A.SeedInnerControlled 𝓡 (fun n ↦ C n + C' n) fun k q ↦ F k q - G k q := ⟨h.1.sub h'.1, h.2.sub h'.2 h.1 h'.1⟩

theorem neg (h : A.SeedInnerControlled 𝓡 C F) : A.SeedInnerControlled 𝓡 C fun k q ↦ -F k q := ⟨h.1.neg, h.2.neg h.1⟩

theorem mul (h : A.SeedInnerControlled 𝓡 C F) (h' : A.SeedInnerControlled 𝓡 C' G) :
    A.SeedInnerControlled 𝓡 (fun n ↦ 2 ^ n * (C n * C' n)) fun k q ↦ F k q * G k q := ⟨h.1.mul h'.1, h.2.mul h'.2 h.1 h'.1⟩

theorem const_mul (h : A.SeedInnerControlled 𝓡 C F) (c : ℝ) :
    A.SeedInnerControlled 𝓡 (fun n ↦ |c| * C n) fun k q ↦ c * F k q := ⟨(Good.const A c).mul h.1, h.2.const_mul h.1 c⟩

theorem sum {β : Type*} (s : Finset β) {F : β → K → Lift → ℝ} {C : β → ℕ → ℝ}
    (h : ∀ b ∈ s, A.SeedInnerControlled 𝓡 (C b) (F b)) :
    A.SeedInnerControlled 𝓡 (fun n ↦ ∑ b ∈ s, C b n) fun k q ↦ ∑ b ∈ s, F b k q :=
  ⟨Good.sum s fun b hb ↦ (h b hb).1, .sum s (fun b hb ↦ (h b hb).2) fun b hb ↦ (h b hb).1⟩

theorem mean (h : A.SeedInnerControlled 𝓡 C F) : A.SeedInnerControlled 𝓡 C (seedTaperMean F) := ⟨h.1.mean, h.2.mean h.1⟩

/-- The scaled rotation in any plane. -/
theorem rot (h : A.SeedInnerControlled 𝓡 C F) (a : Plane) :
    A.SeedInnerControlled 𝓡 (fun n ↦ C (n + 1)) (A.rot a F) := by
  refine ⟨h.1.rot a, ?_⟩
  have h₁ (j : Fin 3) : A.SeedInnerBounded 𝓡 (fun n ↦ C (n + 1)) (A.rot (j + 1, j) F) :=
    ((h.2.rot j).neg (h.1.rot _)).congr fun k q _ ↦ A.seedInner_rot_swap F j (j + 1) k q
  obtain ⟨i, j⟩ := a
  have h₂ : j = i + 1 ∨ i = j + 1 ∨ i = j := by
    revert i j
    decide
  rcases h₂ with rfl | rfl | rfl
  · exact h.2.rot i
  · exact h₁ j
  · -- The rotation in a degenerate plane vanishes.
    have h₃ : ∀ k q, A.rot (i, i) F k q = 0 := fun k q ↦ by
      have := A.seedInner_rot_swap F i i k q
      linarith only [this]
    intro n
    obtain ⟨e, he, h₄⟩ := h.2.rot i n
    refine ⟨e, he, fun k hk q hq hr w hw ↦ ?_⟩
    have h₅ := h₄ k hk q hq hr [] (Nat.zero_le _)
    have h₆ : 0 ≤ C (n + 1) := (mul_nonneg (mixedWordWeight_pos one_pos (A.eps_pos _) []).le (abs_nonneg _)).trans h₅
    have h₇ : A.seedInnerWord (A.rot (i, i) F) w k q = 0 := by
      have h₈ : A.rot (i, i) F = fun _ _ ↦ 0 := funext fun k ↦ funext fun q ↦ h₃ k q
      rw [h₈]
      rcases eq_or_ne w [] with rfl | hw₀
      · rfl
      · exact seedInnerWord_const 0 hw₀ k q
    rw [h₇, abs_zero, mul_zero]
    exact h₆

/-- The time derivative on the angles. -/
theorem dirT (h : A.SeedInnerControlled 𝓡 C F) :
    A.SeedInnerControlled 𝓡 (fun n ↦ C (n + 1)) (seedTaperDir (seedTaperTimeDir A.time) F) := by
  refine ⟨h.1.dirT, fun n ↦ ?_⟩
  obtain ⟨e, he, h₀⟩ := h.2.letter (.inl 0) n
  obtain ⟨e', he', h₁⟩ := h.2.letter (.inl 1) n
  refine ⟨min e e', lt_min he he', fun k hk q hq hr w hw ↦ ?_⟩
  have hP : (1 : ℝ) ≤ A.time := Nat.one_le_cast.mpr A.time_pos
  have hP₀ : (0 : ℝ) < A.time := zero_lt_one.trans_le hP
  have hπ := Real.pi_gt_three
  let a : ℝ := (2 * Real.pi * A.time)⁻¹
  let b : ℝ := Real.sqrt 2 * a
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + b ≤ 1 := by
    have h₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h₃ : 3 ≤ 2 * Real.pi * A.time := by nlinarith only [hP, hπ]
    have h₄ : a * (2 * Real.pi * A.time) = 1 := inv_mul_cancel₀ (by positivity)
    have h₅ : a * 3 ≤ 1 := (mul_le_mul_of_nonneg_left h₃ ha).trans_eq h₄
    have h₆ : b ≤ 2 * a := mul_le_mul_of_nonneg_right h₂ ha
    linarith only [h₅, h₆]
  have hl₀ := h.1.seedInner_letter (some (.inl 0))
  have hl₁ := h.1.seedInner_letter (some (.inl 1))
  -- The time derivative in terms of the two letters.
  have h₂ : ∀ k, EqOn (seedTaperDir (seedTaperTimeDir A.time) F k)
      (fun q ↦ a * A.seedInnerLetter (some (.inl 0)) F k q + b * A.seedInnerLetter (some (.inl 1)) F k q) (A.dom k) := by
    intro k q _
    have h₃ : seedTaperTimeDir A.time = (1 / (A.time : ℝ)) • ((0, (1, 0)) : Lift) +
        (Real.sqrt 2 / (A.time : ℝ)) • ((0, (0, 1)) : Lift) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (0 : ℝ × (ℝ × ℝ)) = _ • 0 + _ • 0
        rw [smul_zero, smul_zero, add_zero]
      · change 1 / (A.time : ℝ) = 1 / (A.time : ℝ) * 1 + Real.sqrt 2 / (A.time : ℝ) * 0
        ring
      · change Real.sqrt 2 / (A.time : ℝ) = 1 / (A.time : ℝ) * 0 + Real.sqrt 2 / (A.time : ℝ) * 1
        ring
    change fderiv ℝ (F k) q (seedTaperTimeDir A.time) = a * (2 * Real.pi * fderiv ℝ (F k) q (0, (1, 0))) +
      b * (2 * Real.pi * fderiv ℝ (F k) q (0, (0, 1)))
    rw [h₃, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [a, b]
    field_simp
  have hω := (mixedWordWeight_pos (lam := 1) one_pos (A.eps_pos (A.base k)) w).le
  have k₀ := h₀ k (hk.trans (min_le_left _ _)) q hq hr w hw
  have k₁ := h₁ k (hk.trans (min_le_right _ _)) q hq hr w hw
  have hC : 0 ≤ C (n + 1) := (mul_nonneg hω (abs_nonneg _)).trans k₀
  rw [seedInnerWord_congr h₂ w k hq, seedInnerWord_add ((Good.const A a).mul hl₀) ((Good.const A b).mul hl₁) w k hq]
  beta_reduce
  rw [seedInnerWord_const_mul hl₀ (fun _ ↦ a) w k hq, seedInnerWord_const_mul hl₁ (fun _ ↦ b) w k hq]
  calc _ ≤ ω 1 (A.eps (A.base k)) w * (a * |A.seedInnerWord (A.seedInnerLetter (some (.inl 0)) F) w k q| +
        b * |A.seedInnerWord (A.seedInnerLetter (some (.inl 1)) F) w k q|) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hω
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * (ω 1 (A.eps (A.base k)) w * |A.seedInnerWord (A.seedInnerLetter (some (.inl 0)) F) w k q|) +
        b * (ω 1 (A.eps (A.base k)) w * |A.seedInnerWord (A.seedInnerLetter (some (.inl 1)) F) w k q|) := by ring
    _ ≤ a * C (n + 1) + b * C (n + 1) := add_le_add (mul_le_mul_of_nonneg_left k₀ ha) (mul_le_mul_of_nonneg_left k₁ hb)
    _ = (a + b) * C (n + 1) := by ring
    _ ≤ _ := mul_le_of_le_one_left hC hab

end SeedInnerControlled

section Layer

variable {S : SeedTaperAtlas ι K} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  {H H' : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ}

local notation "𝔸" => S.layer M hi ε₀ hM hhi hε₀

theorem Good.seedInnerControlled_eps_mul (hH : (𝔸).Good H) :
    (𝔸).SeedInnerControlled 𝓡 (fun _ ↦ 1) fun k q ↦ (𝔸).eps ((𝔸).base k) * H k q :=
  ⟨(Good.eps (𝔸)).mul hH, hH.seedInnerBounded_eps_mul⟩

theorem SeedInnerControlled.of_eqMod (h : (𝔸).SeedInnerControlled 𝓡 C H') (hH : (𝔸).Good H) (he : (𝔸).EqMod 1 H H') :
    (𝔸).SeedInnerControlled 𝓡 (fun n ↦ C n + 1) H := ⟨hH, h.2.of_eqMod h.1 he⟩

theorem SeedInnerTraceBound.controlled {G : K → Lift → ℝ} (h : S.SeedInnerTraceBound C G) (hlo : ∀ k, S.lo k = -2)
    (hG : S.Good G) : (𝔸).SeedInnerControlled 𝓡 C (S.traceAt ε₀ G) := ⟨hG.traceAt hlo, h.bounded hlo hG⟩

theorem seedInnerControlled_radius {ρ : ℝ} (hρ : ∀ r ∈ 𝓡, |r| ≤ ρ) :
    (𝔸).SeedInnerControlled 𝓡 (fun _ ↦ ρ + 1) fun _ q ↦ q.1.1 := ⟨good_radius _, seedInnerBounded_radius hρ⟩

end Layer

end SeedTaperAtlas

end NLW
