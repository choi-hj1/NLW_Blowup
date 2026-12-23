module

public import NLW.Acoustic.SeedInnerPotentialWord
public import NLW.Acoustic.OuterChartRefBackground
import NLW.Acoustic.SeedInnerAlgebra
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactTime
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial bounds of the background of the transition

Section 4.2 and Section 6.3, for the proof of (6.9). In a cap the words of the background of the
outgoing normalization, for the height read from the moving graphs and for the comparison potential
of an actual history, are at most a power of `ε⁻¹` for small `ε`. The power depends on the cap, on
the frequencies and on the order, not on the history. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

open SeedTaperAtlas

/-- The words of a height in the parameter `s = ε² r`, if it is read from a family of the algebra in
the parameter `r`. -/
private theorem exists_height_word_le {ι K : Type*} (S : SeedTaperAtlas ι K) {M hi ε₀ : ℝ} (hM : 0 < M) (hhi : 0 < hi) (hε₀ : ε₀ < 1)
    {F : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hF : (S.layer M hi ε₀ hM hhi hε₀).Good F) (n : ℕ) :
    ∃ ε₁ > (0 : ℝ), ∀ i, (S.layer M hi ε₀ hM hhi hε₀).eps i ≤ ε₁ → ∀ (I : Set ℝ) (J : ℝ) (h : Phys → ℝ),
      (S.layer M hi ε₀ hM hhi hε₀).SeedInnerReading i I J F
        (outerExactTransitionHeight ((S.layer M hi ε₀ hM hhi hε₀).eps i) h) → ∀ r ∈ I, ∀ (θ : Angles) (y : UnitSphere),
          ∀ v : List MixedLetter, v.length ≤ n → |dampingAmbientWord J h v ((S.layer M hi ε₀ hM hhi hε₀).eps i ^ 2 * r, (θ, (y : Space)))| ≤
            ((S.layer M hi ε₀ hM hhi hε₀).eps i ^ (2 * n + 1))⁻¹ := by
  obtain ⟨C, hC, b, hb⟩ := hF.exists_seedInner_word_le n
  obtain ⟨ε₁, hε₁, hsmall⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ C b
  refine ⟨ε₁, hε₁, fun i hi' I J h hread r hr θ y v hv ↦ ?_⟩
  set ε := (S.layer M hi ε₀ hM hhi hε₀).eps i with hεd
  have hε : 0 < ε := (S.layer M hi ε₀ hM hhi hε₀).eps_pos i
  have hε₁ : ε ≤ 1 := (S.layer M hi ε₀ hM hhi hε₀).eps_le_one i
  have h₁ := hb i I _ J hread.reads hread.smooth hread.periodic hread.isOpen hread.subset hread.radius v hv r hr θ y
  have h₂ : outerExactTransitionHeight ε h = h ∘ seedInnerClock hε.ne' := funext fun z ↦ by
    rw [Function.comp_apply, seedInnerClock_apply]
    rfl
  have h₃ := congrFun (seedInner_word_clock hε.ne' J h v) (r, (θ, (y : Space)))
  rw [← h₂] at h₃
  beta_reduce at h₃
  rw [seedInnerClock_apply, smul_eq_mul] at h₃
  have hω := mixedWordWeight_pos (lam := 1) one_pos (pow_pos hε 2) v
  have hωn : (ε ^ 2) ^ n ≤ ω 1 (ε ^ 2) v := pow_le_mixedWordWeight (pow_pos hε 2) (pow_le_one₀ hε.le hε₁)
    (pow_le_one₀ hε.le hε₁) le_rfl v hv
  have hrs := hread.subset hr
  have h₄ : ε * (C * (1 + hi - r) ^ b) ≤ 1 := hsmall i hi' r (by linarith only [hrs.1]) (by
    have : r < hi - 1 := hrs.2
    linarith only [this])
  rw [h₃, abs_mul, abs_of_pos hω] at h₁
  rw [← one_div, le_div_iff₀' (by positivity)]
  calc _ = ε * ((ε ^ 2) ^ n * |dampingAmbientWord J h v (ε ^ 2 * r, (θ, (y : Space)))|) := by
        rw [pow_succ', pow_mul]
        ring
    _ ≤ ε * (C * (1 + hi - r) ^ b) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hωn (abs_nonneg _)).trans h₁) hε.le
    _ ≤ 1 := h₄

/-- Section 4.2 and Section 6.3, for the proof of (6.9): the words of the background in the cap of a
smooth retraction `ρ` through order `m` are at most `ε^(-q)`, for an exponent `q` which depends on
the cap, on `Ω` and on `m` only. The history, the traces, the interval, the relative velocity `w`
and the small change `d` of the radius are arbitrary, and the threshold for `ε` may depend on them.
The height `h` is smooth with nonzero rate and is read from the graphs at the radius `r + ε² d`. -/
theorem exists_seedInner_background_le {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {c₀ : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole c₀) (Ω : Angles) (m : ℕ) : ∃ q : ℕ,
    ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀),
      0 < seedTaperEll N Λ aStar → ∀ {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
        (hs : T.Small M hi ε₀ hM hhi hε₀) {w d : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
        (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w),
      let A := H.family.atlas.layer M hi ε₀ hM hhi hε₀
      A.SeedInnerSmall d → ∃ ε₁ > (0 : ℝ), ∀ i, A.eps i ≤ ε₁ → ∀ (I : Set ℝ) (J : ℝ) (h : Phys → ℝ), 1 ≤ J →
        A.SeedInnerReading i I J (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * A.seedInnerShift d (T.rise ε₀) k q)
          (outerExactTransitionHeight (A.eps i) h) → ContDiff ℝ ∞ h → (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) →
        ∀ r ∈ I, ∀ (θ : Angles) (y : UnitSphere), ∀ v : List MixedLetter, v.length ≤ m →
          ‖outerExactCapWord .outgoing (A.eps i) J Ω h (H.seedInnerReference hs hw i) pole ρ (A.eps i ^ 2 * r, (θ, (y : Space))) v‖ ≤
            (A.eps i ^ q)⁻¹ := by
  obtain ⟨q, e₁, he₁, hback⟩ := exists_outerChartRef_capWord_le hρ hcap Ω m (2 * (m + 2) + 2)
  refine ⟨q, ?_⟩
  intro N Λ hN hΛ aStar d₀ r₀ H hℓ T M hi ε₀ hM hhi hε₀ hs w d hw A hd
  have hrise : A.Good (A.seedInnerShift d (T.rise ε₀)) := hd.shift_good hs.rise_good
  have hF : A.Good fun k q ↦ 1 + A.eps (A.base k) ^ 2 * A.seedInnerShift d (T.rise ε₀) k q :=
    (Good.const A 1).add ((Good.eps_pow A 2).mul hrise)
  obtain ⟨e₂, he₂, hhw⟩ := exists_height_word_le H.family.atlas hM hhi hε₀ hF (m + 2)
  obtain ⟨e₃, he₃, hgw⟩ := H.exists_seedInnerReference_word_le hs hw hℓ (m + 2)
  obtain ⟨C₅, hC₅, b₅, hb₅⟩ := ((hs.seedInnerSpeed_good hd).1 0).exists_abs_le
  obtain ⟨e₅, he₅, hsmall₅⟩ := exists_seedInner_eps_wt_le H.family.atlas M hi ε₀ hM hhi hε₀ (2 * C₅) b₅
  -- The value and the rate of the height.
  obtain ⟨C, hC, b, hb⟩ := ((Good.eps A).mul hrise).exists_seedInner_word_le 1
  obtain ⟨e₄, he₄, hsmall⟩ := exists_seedInner_eps_wt_le H.family.atlas M hi ε₀ hM hhi hε₀ (2 * C) b
  refine ⟨min (min (e₁ / 2) e₂) (min e₃ (min e₄ e₅)), by positivity, ?_⟩
  intro i hi' I J h hJ hread hh hrate r hr θ y v hv
  have h₁ := hi'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ := hi'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ := hi'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ := hi'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h₅ := hi'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε : 0 < A.eps i := A.eps_pos i
  have hε₁ : A.eps i ≤ 1 := A.eps_le_one i
  have hrs := hread.subset hr
  have hrh : r < hi - 1 := hrs.2
  -- The reading of `ε b`.
  obtain ⟨g, hg⟩ := exists_seedInnerReading (A := A) (i := i) ((Good.eps A).mul hrise) hread.isOpen hread.subset hread.radius
  let y₁ := ρ (y : Space)
  let x₀ : Phys := (A.eps i ^ 2 * r, (θ, (y₁ : Space)))
  have hgb (v : List MixedLetter) (hv : v.length ≤ 1) : A.eps i * |dampingAmbientWord J g v (r, (θ, (y₁ : Space)))| ≤ 1 / 2 := by
    have k₁ := hb i I g J hg.reads hg.smooth hg.periodic hg.isOpen hg.subset hg.radius v hv r hr θ y₁
    have k₂ : A.eps i * (2 * C * (1 + hi - r) ^ b) ≤ 1 := hsmall i h₄ r (by linarith only [hrs.1]) (by linarith only [hrh])
    have k₃ := mul_le_mul_of_nonneg_left k₁ hε.le
    change _ ≤ A.eps i * (C * (1 + hi - r) ^ b) at k₃
    linarith only [k₂, k₃]
  have hhg : A.SeedInnerReading i I J (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * A.seedInnerShift d (T.rise ε₀) k q)
      fun z ↦ 1 + A.eps i * g z := by
    have k₁ : A.SeedInnerReading i I J (fun _ _ ↦ (1 : ℝ)) fun _ ↦ 1 :=
      ⟨fun _ _ _ _ _ ↦ rfl, contDiff_const, fun _ _ ↦ rfl, hread.isOpen, hread.subset, hread.radius⟩
    exact (k₁.add (hg.const_mul (A.eps i))).congr fun k hk q _ _ ↦ by
      rw [hk]
      ring
  have hhw' (v : List MixedLetter) := hread.word_eq hhg hF hr θ y₁ v
  have hval : h x₀ = 1 + A.eps i * g (r, (θ, (y₁ : Space))) := hhw' []
  have hv₀ := hgb [] (Nat.zero_le _)
  have hv₁ := hgb [none] le_rfl
  have hh₀ : |h x₀| ≤ 4 := by
    rw [hval]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_pos hε]
    change A.eps i * |g (r, (θ, (y₁ : Space)))| ≤ 1 / 2 at hv₀
    linarith only [hv₀]
  -- The rate.
  have hrt : |dampingAmbientWord J h [none] x₀ + 1| ≤ 1 / 2 := by
    obtain ⟨k, hk, q, hq, hqr, hw₁⟩ := hread.exists_word_eq hF hr θ y₁
    have k₁ : outerExactTransitionHeight (A.eps i) h = h ∘ seedInnerClock hε.ne' := funext fun z ↦ by
      rw [Function.comp_apply, seedInnerClock_apply]
      rfl
    have k₂ := congrFun (seedInner_word_clock hε.ne' J h [none]) (r, (θ, (y₁ : Space)))
    rw [← k₁, hw₁ [none]] at k₂
    beta_reduce at k₂
    rw [seedInnerClock_apply, smul_eq_mul] at k₂
    have k₃ : A.seedInnerWord (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * A.seedInnerShift d (T.rise ε₀) k q) [none] k q =
        A.eps i ^ 2 * -(1 + A.eps i * hs.seedInnerSpeed d k q) := by
      have k₄ := seedInnerWord_add (Good.const A 1) ((Good.eps_pow A 2).mul hrise) [none] k hq
      have k₅ := seedInnerWord_const_mul hrise (fun i ↦ A.eps i ^ 2) [none] k hq
      have k₆ := seedInnerWord_const (A := A) (1 : ℝ) (List.cons_ne_nil none []) k q
      have k₇ := hs.seedInner_rise_radial hd hq
      refine k₄.trans ?_
      beta_reduce
      rw [k₆, zero_add]
      refine k₅.trans ?_
      beta_reduce
      rw [hk] at k₇ ⊢
      exact congrArg (A.eps i ^ 2 * ·) k₇
    have k₄ : dampingAmbientWord J h [none] x₀ = -(1 + A.eps i * hs.seedInnerSpeed d k q) := by
      have k₅ : ω 1 (A.eps i ^ 2) [none] = A.eps i ^ 2 := mul_one _
      rw [k₃, k₅] at k₂
      exact (mul_left_cancel₀ (pow_ne_zero 2 hε.ne') k₂).symm
    have k₅ : A.eps i * |hs.seedInnerSpeed d k q| ≤ 1 / 2 := by
      have k₆ := hb₅ k q hq
      change _ ≤ C₅ * (1 + hi - q.1.1) ^ b₅ at k₆
      rw [hqr] at k₆
      have k₇ : A.eps i * (2 * C₅ * (1 + hi - r) ^ b₅) ≤ 1 := hsmall₅ i h₅ r (by linarith only [hrs.1]) (by linarith only [hrh])
      have k₈ := mul_le_mul_of_nonneg_left k₆ hε.le
      linarith only [k₇, k₈]
    have k₆ : dampingAmbientWord J h [none] x₀ + 1 = -(A.eps i * hs.seedInnerSpeed d k q) := by
      rw [k₄]
      ring
    rw [k₆, abs_neg, abs_mul, abs_of_pos hε]
    exact k₅
  have hrt' := abs_le.mp hrt
  have hneg : dampingAmbientWord J h [none] x₀ < 0 := by linarith only [hrt'.2]
  have hpow {a b : ℕ} (hab : a ≤ b) : (A.eps i ^ a)⁻¹ ≤ (A.eps i ^ b)⁻¹ :=
    inv_anti₀ (pow_pos hε b) (pow_le_pow_of_le_one hε.le hε₁ hab)
  refine hback hε (by linarith only [h₁, he₁]) hJ hh hrate (H.contDiff_seedInnerReference hs hw hℓ i) hh₀ ?_ ?_
    (fun v _ hv ↦ (hhw i h₂ I J h hread r hr θ y₁ v hv).trans (hpow (by omega))) (fun v hv ↦ ?_) v hv
  · rw [abs_of_neg hneg]
    linarith only [hrt'.2]
  · rw [abs_of_neg hneg]
    linarith only [hrt'.1]
  · -- The potential on the graph.
    have hy₁ := mem_sphere_zero_iff_norm.mp y₁.2
    obtain ⟨k, hk, hz⟩ := exists_mem_seedInnerDom (A := A) i hr θ (norm_ne_zero_iff.mp (hy₁.trans_ne one_ne_zero))
    obtain ⟨Q, -, hQ, -, hch⟩ := H.seedInner_graph_point hs hd hread hk hz hy₁
    exact (hgw i h₃ J hread.radius k hk Q hQ (h x₀, x₀.2) ⟨mem_univ _, hz.2⟩ hy₁ hch v hv).trans (hpow (by omega))

end NLW
