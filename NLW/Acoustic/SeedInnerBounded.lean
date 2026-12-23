module

public import NLW.Acoustic.SeedInnerAlgebra
public import NLW.Acoustic.SeedInnerBounds
public import NLW.Acoustic.SeedInnerTame
public import NLW.Acoustic.SeedInnerUniform
import NLW.Acoustic.SeedTaperSignGraph
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families with explicit bounds for small `ε`

Proposition 4.3. A family of the algebra on a logarithmic interval has the bounds `C n` over a set
of radii if its weighted words through order `n` are at most `C n` there for small `ε`. The
threshold for `ε` may depend on everything. The bounds are explicit under sums, products, means and
changes of order `ε`. A trace at `κ = 1` has the bounds of `SeedInnerTraceBound` with the same
sequence, for every length of the interval. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter
local notation "Plane" => Fin 3 × Fin 3
local notation "ω" => mixedWordWeight

namespace SeedTaperAtlas

variable {ι K : Type*}

/-- The words of `F` through order `n`, with the weight `ε` for the letter of the first variable,
are at most `C n` at all points with radius in `𝓡`, for all `ε` below a threshold which may depend
on `n`. -/
@[expose] def SeedInnerBounded (A : SeedTaperAtlas ι K) (𝓡 : Set ℝ) (C : ℕ → ℝ) (F : K → Lift → ℝ) : Prop :=
  ∀ n, ∃ ε₁ > (0 : ℝ), ∀ k, A.eps (A.base k) ≤ ε₁ → ∀ q ∈ A.dom k, q.1.1 ∈ 𝓡 → ∀ w : List MixedLetter, w.length ≤ n →
    ω 1 (A.eps (A.base k)) w * |A.seedInnerWord F w k q| ≤ C n

variable {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ} {𝓡 : Set ℝ} {C C' : ℕ → ℝ}

private theorem weight_le (A : SeedTaperAtlas ι K) (k : K) (w : List MixedLetter) : ω 1 (A.eps (A.base k)) w ≤ 1 :=
  mixedWordWeight_le_one one_pos (A.eps_pos _) le_rfl (A.eps_le_one _) w

private theorem weight_nonneg (A : SeedTaperAtlas ι K) (k : K) (w : List MixedLetter) : 0 ≤ ω 1 (A.eps (A.base k)) w :=
  (mixedWordWeight_pos one_pos (A.eps_pos _) w).le

namespace SeedInnerBounded

theorem mono (h : A.SeedInnerBounded 𝓡 C F) (hC : ∀ n, C n ≤ C' n) : A.SeedInnerBounded 𝓡 C' F := fun n ↦ by
  obtain ⟨ε₁, hε₁, h⟩ := h n
  exact ⟨ε₁, hε₁, fun k hk q hq hr w hw ↦ (h k hk q hq hr w hw).trans (hC n)⟩

theorem subset (h : A.SeedInnerBounded 𝓡 C F) {𝓡' : Set ℝ} (hs : 𝓡' ⊆ 𝓡) : A.SeedInnerBounded 𝓡' C F := fun n ↦ by
  obtain ⟨ε₁, hε₁, h⟩ := h n
  exact ⟨ε₁, hε₁, fun k hk q hq hr w hw ↦ h k hk q hq (hs hr) w hw⟩

/-- The bounds depend on the values for small `ε` only. -/
theorem congr_small (h : A.SeedInnerBounded 𝓡 C F) {t : ℝ} (ht : 0 < t)
    (he : ∀ k, A.eps (A.base k) ≤ t → EqOn (G k) (F k) (A.dom k)) : A.SeedInnerBounded 𝓡 C G := fun n ↦ by
  obtain ⟨ε₁, hε₁, h⟩ := h n
  refine ⟨min ε₁ t, lt_min hε₁ ht, fun k hk q hq hr w hw ↦ ?_⟩
  -- The words at one chart use the values in this chart only.
  have h₁ : ∀ w : List MixedLetter, EqOn (A.seedInnerWord G w k) (A.seedInnerWord F w k) (A.dom k) := by
    intro w
    induction w with
    | nil => exact he k (hk.trans (min_le_right _ _))
    | cons l w ih =>
      intro q hq
      have hf : fderiv ℝ (A.seedInnerWord G w k) q = fderiv ℝ (A.seedInnerWord F w k) q :=
        (ih.eventuallyEq_of_mem ((A.isOpen_dom k).mem_nhds hq)).fderiv_eq
      rcases l with _ | i | i
      · exact congrArg (fun T : Lift →L[ℝ] ℝ ↦ T _) hf
      · exact congrArg (fun T : Lift →L[ℝ] ℝ ↦ 2 * Real.pi * T _) hf
      · exact congrArg (fun T : Lift →L[ℝ] ℝ ↦ T (A.rotDir (i, i + 1) k q)) hf
  rw [h₁ w hq]
  exact h k (hk.trans (min_le_left _ _)) q hq hr w hw

theorem congr (h : A.SeedInnerBounded 𝓡 C F) (he : ∀ k, EqOn (G k) (F k) (A.dom k)) : A.SeedInnerBounded 𝓡 C G :=
  h.congr_small one_pos fun k _ ↦ he k

theorem const (c : ℝ) : A.SeedInnerBounded 𝓡 (fun _ ↦ |c|) fun _ _ ↦ c := fun n ↦ by
  refine ⟨1, one_pos, fun k _ q _ _ w _ ↦ ?_⟩
  rcases eq_or_ne w [] with rfl | hw
  · exact (one_mul _).le
  · rw [seedInnerWord_const c hw, abs_zero, mul_zero]
    exact abs_nonneg c

theorem add (h : A.SeedInnerBounded 𝓡 C F) (h' : A.SeedInnerBounded 𝓡 C' G) (hF : A.Good F) (hG : A.Good G) :
    A.SeedInnerBounded 𝓡 (fun n ↦ C n + C' n) fun k q ↦ F k q + G k q := fun n ↦ by
  obtain ⟨e, he, h⟩ := h n
  obtain ⟨e', he', h'⟩ := h' n
  refine ⟨min e e', lt_min he he', fun k hk q hq hr w hw ↦ ?_⟩
  rw [seedInnerWord_add hF hG w k hq]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (weight_nonneg A k w)).trans ?_
  rw [mul_add]
  exact add_le_add (h k (hk.trans (min_le_left _ _)) q hq hr w hw) (h' k (hk.trans (min_le_right _ _)) q hq hr w hw)

theorem const_mul (h : A.SeedInnerBounded 𝓡 C F) (hF : A.Good F) (c : ℝ) :
    A.SeedInnerBounded 𝓡 (fun n ↦ |c| * C n) fun k q ↦ c * F k q := fun n ↦ by
  obtain ⟨e, he, h⟩ := h n
  refine ⟨e, he, fun k hk q hq hr w hw ↦ ?_⟩
  rw [seedInnerWord_const_mul hF (fun _ ↦ c) w k hq, abs_mul]
  calc _ = |c| * (ω 1 (A.eps (A.base k)) w * |A.seedInnerWord F w k q|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h k hk q hq hr w hw) (abs_nonneg c)

theorem neg (h : A.SeedInnerBounded 𝓡 C F) (hF : A.Good F) : A.SeedInnerBounded 𝓡 C fun k q ↦ -F k q :=
  ((h.const_mul hF (-1)).mono fun n ↦ by rw [abs_neg, abs_one, one_mul]).congr fun k q _ ↦ (neg_one_mul _).symm

theorem sub (h : A.SeedInnerBounded 𝓡 C F) (h' : A.SeedInnerBounded 𝓡 C' G) (hF : A.Good F) (hG : A.Good G) :
    A.SeedInnerBounded 𝓡 (fun n ↦ C n + C' n) fun k q ↦ F k q - G k q :=
  (h.add (h'.neg hG) hF hG.neg).congr fun k q _ ↦ sub_eq_add_neg _ _

theorem mul (h : A.SeedInnerBounded 𝓡 C F) (h' : A.SeedInnerBounded 𝓡 C' G) (hF : A.Good F) (hG : A.Good G) :
    A.SeedInnerBounded 𝓡 (fun n ↦ 2 ^ n * (C n * C' n)) fun k q ↦ F k q * G k q := fun n ↦ by
  obtain ⟨e, he, h⟩ := h n
  obtain ⟨e', he', h'⟩ := h' n
  exact ⟨min e e', lt_min he he', fun k hk q hq hr ↦ seedInnerWord_mul_le (A.eps_pos _) hq n hF hG
    (h k (hk.trans (min_le_left _ _)) q hq hr) (h' k (hk.trans (min_le_right _ _)) q hq hr)⟩

theorem sum {β : Type*} (s : Finset β) {F : β → K → Lift → ℝ} {C : β → ℕ → ℝ}
    (h : ∀ b ∈ s, A.SeedInnerBounded 𝓡 (C b) (F b)) (hF : ∀ b ∈ s, A.Good (F b)) :
    A.SeedInnerBounded 𝓡 (fun n ↦ ∑ b ∈ s, C b n) fun k q ↦ ∑ b ∈ s, F b k q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ((const (A := A) (𝓡 := 𝓡) 0).mono fun n ↦ by rw [abs_zero, Finset.sum_empty]).congr fun k q _ ↦ Finset.sum_empty
  | insert b s hb ih =>
    have h₁ := (h b (Finset.mem_insert_self b s)).add (ih (fun c hc ↦ h c (Finset.mem_insert_of_mem hc))
      fun c hc ↦ hF c (Finset.mem_insert_of_mem hc)) (hF b (Finset.mem_insert_self b s))
        (Good.sum s fun c hc ↦ hF c (Finset.mem_insert_of_mem hc))
    exact (h₁.mono fun n ↦ by rw [Finset.sum_insert hb]).congr fun k q _ ↦ Finset.sum_insert hb

/-- One letter which is not the derivative in the first variable. -/
theorem letter (h : A.SeedInnerBounded 𝓡 C F) (l : Fin 2 ⊕ Fin 3) :
    A.SeedInnerBounded 𝓡 (fun n ↦ C (n + 1)) (A.seedInnerLetter (some l) F) := fun n ↦ by
  obtain ⟨e, he, h⟩ := h (n + 1)
  refine ⟨e, he, fun k hk q hq hr w hw ↦ ?_⟩
  have h₁ := h k hk q hq hr (w ++ [some l]) (by rw [List.length_append, List.length_singleton]; omega)
  rw [seedInnerWord_append, mixedWordWeight_append] at h₁
  have h₂ : ω 1 (A.eps (A.base k)) [some l] = 1 := one_mul 1
  rw [h₂, mul_one] at h₁
  exact h₁

theorem rot (h : A.SeedInnerBounded 𝓡 C F) (j : Fin 3) :
    A.SeedInnerBounded 𝓡 (fun n ↦ C (n + 1)) (A.rot (j, j + 1) F) := h.letter (.inr j)

/-- The angular mean. -/
theorem mean (h : A.SeedInnerBounded 𝓡 C F) (hF : A.Good F) : A.SeedInnerBounded 𝓡 C (seedTaperMean F) := fun n ↦ by
  obtain ⟨e, he, h⟩ := h n
  refine ⟨e, he, fun k hk q hq hr w hw ↦ ?_⟩
  have hω := mixedWordWeight_pos (lam := 1) one_pos (A.eps_pos (A.base k)) w
  rw [seedInnerWord_mean hF w k hq, ← le_div_iff₀' hω]
  refine abs_seedInner_mean_le (hF.seedInner_word w) hq fun α ↦ ?_
  rw [le_div_iff₀' hω]
  exact h k hk (q.1, α) ⟨hq.1, mem_univ _⟩ hr w hw

/-- The weighted bounds of a function on the section which is read from the family, at the radii of
`𝓡`. -/
theorem exists_tame (h : A.SeedInnerBounded 𝓡 C F) (hF : A.Good F) (n : ℕ) : ∃ ε₁ > (0 : ℝ), ∀ i, A.eps i ≤ ε₁ →
    ∀ (I : Set ℝ) (J : ℝ) (f : Phys → ℝ), A.SeedInnerReading i I J F f → ∀ r ∈ I, r ∈ 𝓡 →
      ∀ (θ : Angles) (v : UnitSphere), OuterChartRefTame J 1 (A.eps i) 1 n (C n) f (r, (θ, (v : Space))) := by
  obtain ⟨e, he, h⟩ := h n
  refine ⟨e, he, fun i hi I J f hf r hr hr' θ v ↦ hf.tame_of_le hF hr (fun k hk q hq hqr ↦ ?_)
    (fun w _ hw k hk q hq hqr ↦ ?_) θ v⟩
  · have h₁ := h k (by rw [hk]; exact hi) q hq (by rw [hqr]; exact hr') [] (Nat.zero_le _)
    exact (one_mul _).symm.trans_le h₁
  · have h₁ := h k (by rw [hk]; exact hi) q hq (by rw [hqr]; exact hr') w hw
    rw [hk] at h₁
    rwa [mul_one]

end SeedInnerBounded

section Layer

variable {S : SeedTaperAtlas ι K} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  {H H' : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ}

local notation "𝔸" => S.layer M hi ε₀ hM hhi hε₀

/-- A family of the algebra times `ε` has the bound one over the whole logarithmic interval. -/
theorem Good.seedInnerBounded_eps_mul (hH : (𝔸).Good H) :
    (𝔸).SeedInnerBounded 𝓡 (fun _ ↦ 1) fun k q ↦ (𝔸).eps ((𝔸).base k) * H k q := fun n ↦ by
  have h (w : List MixedLetter) := ((hH.seedInner_word w).1 0).exists_abs_le
  choose D hD b hb using h
  have hfin : {w : List MixedLetter | w.length ≤ n}.Finite := List.finite_length_le MixedLetter n
  let s := hfin.toFinset
  have hDs : 0 ≤ ∑ w ∈ s, D w := Finset.sum_nonneg fun w _ ↦ hD w
  obtain ⟨e, he, hsmall⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ (∑ w ∈ s, D w) (∑ w ∈ s, b w)
  refine ⟨e, he, fun k hk q hq _ w hw ↦ ?_⟩
  have hws : w ∈ s := hfin.mem_toFinset.mpr hw
  have hwt := (𝔸).one_le_wt hq
  rw [seedInnerWord_const_mul hH (𝔸).eps w k hq, abs_mul, abs_of_pos ((𝔸).eps_pos _)]
  refine (mul_le_of_le_one_left (mul_nonneg ((𝔸).eps_pos _).le (abs_nonneg _)) (weight_le (𝔸) k w)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ((𝔸).eps_pos _).le)
    (hsmall ((𝔸).base k) hk q.1.1 (by rw [← (𝔸).lo_eq]; exact hq.1.1.1) hq.1.1.2)
  exact (hb w k q hq).trans (mul_le_mul (Finset.single_le_sum (fun w _ ↦ hD w) hws)
    (pow_le_pow_right₀ hwt (Finset.single_le_sum (fun w _ ↦ Nat.zero_le (b w)) hws))
      (pow_nonneg (zero_le_one.trans hwt) _) hDs)

/-- A change of order `ε` adds one to the bounds. -/
theorem SeedInnerBounded.of_eqMod (h : (𝔸).SeedInnerBounded 𝓡 C H') (hH' : (𝔸).Good H') (he : (𝔸).EqMod 1 H H') :
    (𝔸).SeedInnerBounded 𝓡 (fun n ↦ C n + 1) H := by
  obtain ⟨E, hE, he⟩ := he
  refine (h.add hE.seedInnerBounded_eps_mul hH' ((Good.eps (𝔸)).mul hE)).congr fun k q hq ↦ ?_
  have := he k q hq
  rwa [pow_one] at this

/-- The trace at `κ = 1` has the bounds of the traces over the whole logarithmic interval. -/
theorem SeedInnerTraceBound.bounded {G : K → Lift → ℝ} (h : S.SeedInnerTraceBound C G) (hlo : ∀ k, S.lo k = -2)
    (hG : S.Good G) : (𝔸).SeedInnerBounded 𝓡 C (S.traceAt ε₀ G) := fun n ↦ by
  obtain ⟨e, he, h⟩ := h n
  refine ⟨e, he, fun k hk q hq _ w hw ↦ ?_⟩
  have h₁ (w : List MixedLetter) (hw : w.length ≤ n) := h k.1 hk q.1.2 hq.1.2 q.2 w hw
  rw [seedInnerWord_traceAt hlo hG w k hq]
  split_ifs with hn
  · change _ * |(0 : ℝ)| ≤ _
    rw [abs_zero, mul_zero]
    exact (abs_nonneg _).trans (h₁ [] (Nat.zero_le _))
  · exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le (𝔸) k w)).trans (h₁ w hw)

/-- The derivative in the first variable of a function with bounds at `κ = 1`. -/
theorem SeedInnerTraceBound.dirR {G : K → Lift → ℝ} (h : S.SeedInnerTraceBound C G) :
    S.SeedInnerTraceBound (fun n ↦ C (n + 1)) (seedTaperDir ((1, 0), 0) G) := fun n ↦ by
  obtain ⟨e, he, h⟩ := h (n + 1)
  refine ⟨e, he, fun k hk y hy α w hw ↦ ?_⟩
  have h₁ := h k hk y hy α (w ++ [none]) (by rw [List.length_append, List.length_singleton]; omega)
  rw [seedInnerWord_append] at h₁
  exact h₁

/-- A family without angular dependence whose values are at most `C₀`. The words of positive order
gain a factor `ε`. -/
theorem SeedInnerBounded.of_slow (hH : (𝔸).Good H) (hs : SeedTaperSlow (𝔸).toSeedTaperWindow H) {C₀ e : ℝ} (he : 0 < e)
    (h : ∀ k, (𝔸).eps ((𝔸).base k) ≤ e → ∀ q ∈ (𝔸).dom k, |H k q| ≤ C₀) :
    (𝔸).SeedInnerBounded 𝓡 (fun _ ↦ C₀ + 1) H := fun n ↦ by
  have h₀ (w : List MixedLetter) := ((seedInnerSlowWord_good hH hs w).1.1 0).exists_abs_le
  choose D hD b hb using h₀
  have hfin : {w : List MixedLetter | w.length ≤ n}.Finite := List.finite_length_le MixedLetter n
  let s := hfin.toFinset
  have hDs : 0 ≤ ∑ w ∈ s, D w := Finset.sum_nonneg fun w _ ↦ hD w
  obtain ⟨e₁, he₁, hsmall⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ (∑ w ∈ s, D w) (∑ w ∈ s, b w)
  refine ⟨min e e₁, lt_min he he₁, fun k hk q hq _ w hw ↦ ?_⟩
  have hv := h k (hk.trans (min_le_left _ _)) q hq
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans hv
  rcases eq_or_ne w [] with rfl | hw₀
  · refine (one_mul _).le.trans (hv.trans ?_)
    linarith only
  have hws : w ∈ s := hfin.mem_toFinset.mpr hw
  have hwt := (𝔸).one_le_wt hq
  have hε := (𝔸).eps_pos ((𝔸).base k)
  have h₁ : ω 1 ((𝔸).eps ((𝔸).base k)) w * |(𝔸).seedInnerWord H w k q| =
      (𝔸).eps ((𝔸).base k) ^ w.length * |(𝔸).seedInnerSlowWord H w k q| := by
    have h := congrArg abs (seedInner_word_slow hH hs w k q hq)
    rw [abs_mul, abs_mul, abs_of_nonneg (weight_nonneg (𝔸) k w), abs_of_pos (pow_pos hε _)] at h
    exact h
  have h₂ : (𝔸).eps ((𝔸).base k) ^ w.length ≤ (𝔸).eps ((𝔸).base k) :=
    pow_le_of_le_one hε.le ((𝔸).eps_le_one _) (List.length_pos_iff.mpr hw₀).ne'
  rw [h₁]
  refine le_trans ?_ (le_add_of_nonneg_left hC₀)
  refine (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans (le_trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    (hsmall ((𝔸).base k) (hk.trans (min_le_right _ _)) q.1.1 (by rw [← (𝔸).lo_eq]; exact hq.1.1.1) hq.1.1.2))
  exact (hb w k q hq).trans (mul_le_mul (Finset.single_le_sum (fun w _ ↦ hD w) hws)
    (pow_le_pow_right₀ hwt (Finset.single_le_sum (fun w _ ↦ Nat.zero_le (b w)) hws))
      (pow_nonneg (zero_le_one.trans hwt) _) hDs)

/-- The radius, over a bounded set of radii. -/
theorem seedInnerBounded_radius {ρ : ℝ} (hρ : ∀ r ∈ 𝓡, |r| ≤ ρ) :
    (𝔸).SeedInnerBounded 𝓡 (fun _ ↦ ρ + 1) fun _ q ↦ q.1.1 := fun n ↦ by
  refine ⟨1, one_pos, fun k _ q hq hr w _ ↦ ?_⟩
  have hv := hρ _ hr
  have h₀ : 0 ≤ ρ := (abs_nonneg _).trans hv
  rcases List.eq_nil_or_concat w with rfl | ⟨v, l, rfl⟩
  · refine (one_mul _).le.trans (hv.trans ?_)
    linarith only
  rw [List.concat_eq_append, seedInnerWord_append]
  -- One letter gives a constant.
  let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have hd (d : Lift) (q : Lift) : fderiv ℝ (fun q : Lift ↦ q.1.1) q d = d.1.1 := DFunLike.congr_fun ℓ.fderiv d
  have h₁ : ∃ c, |c| ≤ 1 ∧ (𝔸).seedInnerWord (fun _ q ↦ q.1.1) [l] = fun _ _ ↦ c := by
    rcases l with _ | i | i
    · exact ⟨1, abs_one.le, funext fun k ↦ funext fun q ↦ hd _ q⟩
    · refine ⟨0, by rw [abs_zero]; exact zero_le_one, funext fun k ↦ funext fun q ↦ ?_⟩
      change 2 * Real.pi * fderiv ℝ (fun q : Lift ↦ q.1.1) q _ = 0
      rw [hd]
      exact mul_zero _
    · exact ⟨0, by rw [abs_zero]; exact zero_le_one, funext fun k ↦ funext fun q ↦ hd _ q⟩
  obtain ⟨c, hc, h₁⟩ := h₁
  rw [h₁]
  have h₂ : |(𝔸).seedInnerWord (fun _ _ ↦ c) v k q| ≤ 1 := by
    rcases eq_or_ne v [] with rfl | hv
    · exact hc
    · rw [seedInnerWord_const c hv, abs_zero]
      exact zero_le_one
  refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le (𝔸) k _)).trans (h₂.trans ?_)
  linarith only [h₀]

end Layer

end SeedTaperAtlas

end NLW
