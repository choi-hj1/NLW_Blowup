module

public import NLW.Acoustic.SeedInnerBack
public import NLW.Acoustic.SeedInnerTame
public import NLW.Acoustic.SeedInnerDensity
public import NLW.Acoustic.OuterChartRefCap
public import NLW.Acoustic.OuterExactModel
import all NLW.Acoustic.SeedInnerBack
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteFlowCharts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar functions of the transition on the section

Section 4.2 and Section 6.3, for the proof of (6.9). For graphs `κ = 1 + ε² b` over the sphere, read
from a family `b` of the layer algebra, and a comparison potential whose velocity, slope and
residual on the graphs are read from families, the scalar functions of the background of the
transition are values of families: the normalized speed and slopes, the time coefficient, the
reaction coefficient and the derivatives of the multiplier. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Plane" => Fin 3 × Fin 3
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- The words of a function read in the parameter `r = s / ε²`: every letter of the evolution
parameter gives the factor `ε²`. -/
theorem seedInner_word_clock {ε : ℝ} (hε : ε ≠ 0) (J : ℝ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Phys → W) (w : List MixedLetter) : dampingAmbientWord J (f ∘ seedInnerClock hε) w =
      fun z ↦ ω 1 (ε ^ 2) w • dampingAmbientWord J f w (seedInnerClock hε z) := by
  induction w with
  | nil => exact funext fun z ↦ (one_smul ℝ _).symm
  | cons l w ih =>
    funext z
    have hl : seedInnerClock hε (dampingVelocity J l z) =
        ω 1 (ε ^ 2) [l] • dampingVelocity J l (seedInnerClock hε z) := by
      rw [seedInnerClock_apply, seedInnerClock_apply]
      rcases l with _ | l
      · change (ε ^ 2 * 1, (0 : Angles × Space)) = (ε ^ 2 * 1) • ((1 : ℝ), (0 : Angles × Space))
        rw [mul_one]
        exact Prod.ext (mul_one _).symm (smul_zero _).symm
      · change (ε ^ 2 * 0, flowVelocity J z.2 l) = ((1 : ℝ) * 1) • ((0 : ℝ), flowVelocity J z.2 l)
        rw [mul_zero, one_mul, one_smul]
    have h₁ : dampingAmbientWord J (f ∘ seedInnerClock hε) (l :: w) z =
        fderiv ℝ (dampingAmbientWord J (f ∘ seedInnerClock hε) w) z (dampingVelocity J l z) := rfl
    have h₂ : (fun z ↦ ω 1 (ε ^ 2) w • dampingAmbientWord J f w (seedInnerClock hε z)) =
        (ω 1 (ε ^ 2) w • dampingAmbientWord J f w) ∘ seedInnerClock hε := rfl
    have h₃ : fderiv ℝ ((ω 1 (ε ^ 2) w • dampingAmbientWord J f w) ∘ seedInnerClock hε) z (dampingVelocity J l z) =
        fderiv ℝ (ω 1 (ε ^ 2) w • dampingAmbientWord J f w) (seedInnerClock hε z)
          (seedInnerClock hε (dampingVelocity J l z)) := congrArg (fun T : Phys →L[ℝ] W ↦ T (dampingVelocity J l z))
      ((seedInnerClock hε).comp_right_fderiv (f := ω 1 (ε ^ 2) w • dampingAmbientWord J f w) (x := z))
    rw [h₁, ih, h₂, h₃, hl, map_smul, fderiv_const_smul_field]
    change _ • ω 1 (ε ^ 2) w • dampingAmbientWord J f (l :: w) (seedInnerClock hε z) = _
    rw [smul_smul]
    congr 1
    rcases l with _ | l
    · change ε ^ 2 * 1 * _ = ε ^ 2 * _
      rw [mul_one]
    · change (1 : ℝ) * 1 * _ = 1 * _
      rw [mul_one]

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The sum of the squares of the three rotations. -/
theorem seedInner_sum_rot_sq (F : K → Lift → ℝ) (k : K) (q : Lift) :
    1 / 2 * ∑ a : Plane, A.rot a F k q ^ 2 = ∑ j : Fin 3, A.rot (j, j + 1) F k q ^ 2 := by
  have hs (a b : Fin 3) : A.rot (b, a) F k q = -A.rot (a, b) F k q := by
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
  have h₀ (a : Fin 3) : A.rot (a, a) F k q = 0 := by
    have := hs a a
    linarith only [this]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, h₀]
  have e₁ : A.rot (0, 0 + 1) F k q = A.rot (0, 1) F k q := rfl
  have e₂ : A.rot (1, 1 + 1) F k q = A.rot (1, 2) F k q := rfl
  have e₃ : A.rot (2, 2 + 1) F k q = A.rot (2, 0) F k q := rfl
  rw [e₁, e₂, e₃, hs 0 1, hs 1 2, hs 2 0]
  ring

/-- The graphs `κ = 1 + ε² b` for a height `h` in the parameter `s = ε² r` and the comparison
potential `G`, over the radii `r ∈ I`, for the parameters `i`: the families of the normalized speed
`s`, of the velocity `R` and of its radial derivative `R₁`, and of the residual `X` of the leading
equation on the graphs. -/
structure SeedInnerProfile (i : ι) (I : Set ℝ) (J L : ℝ) (Ω : Angles) (h G : Phys → ℝ)
    (b s R R₁ X : K → Lift → ℝ) : Prop where
  clock : (2 * Real.pi) • Ω = (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ))
  height : A.SeedInnerReading i I J (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * b k q)
    (outerExactTransitionHeight (A.eps i) h)
  rise_good : A.Good b
  speed_good : A.Good s
  speed_eq : ∀ k, ∀ q ∈ A.dom k, seedTaperDir ((1, 0), 0) b k q = -(1 + A.eps (A.base k) * s k q)
  velocity : ∀ k, A.base k = i → ∀ z ∈ A.seedInnerDom k I, ‖z.2.2‖ = 1 →
    2 * dampingAmbientWord J G [none] (h (A.eps i ^ 2 * z.1, z.2), z.2) = R k (A.seedInnerChart k z)
  slope : ∀ k, A.base k = i → ∀ z ∈ A.seedInnerDom k I, ‖z.2.2‖ = 1 →
    2 * dampingAmbientWord J G [none, none] (h (A.eps i ^ 2 * z.1, z.2), z.2) = R₁ k (A.seedInnerChart k z)
  residual : ∀ k, A.base k = i → ∀ z ∈ A.seedInnerDom k I, ‖z.2.2‖ = 1 →
    outerExactModel (A.eps i * J) L ((A.eps i)⁻¹ • Ω) G (h (A.eps i ^ 2 * z.1, z.2), z.2) =
      X k (A.seedInnerChart k z)

/-- The reaction coefficient of the transition. -/
@[expose] def seedInnerReaction (b s R R₁ : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (1 + A.eps (A.base k) * s k q) * (R₁ k q * (R k q)⁻¹ ^ 2 -
    1 / 4 * ∑ j : Fin 3, A.rot (j, j + 1) (A.rot (j, j + 1) b) k q)

variable {A} {i : ι} {I : Set ℝ} {J L : ℝ} {Ω : Angles} {h G : Phys → ℝ} {b s R R₁ X : K → Lift → ℝ}

namespace SeedInnerProfile

variable (P : A.SeedInnerProfile i I J L Ω h G b s R R₁ X)
include P

/-- The words of the height on the section, from the families of the words of `b`. -/
private theorem height_word {k : K} (hk : A.base k = i) {z : Phys} (hz : z ∈ A.seedInnerDom k I) (hz₁ : ‖z.2.2‖ = 1)
    (w : List MixedLetter) : ω 1 (A.eps i ^ 2) w * dampingAmbientWord J h w (A.eps i ^ 2 * z.1, z.2) =
      A.seedInnerWord (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * b k q) w k (A.seedInnerChart k z) := by
  have hε := (A.eps_pos i).ne'
  have hgood : A.Good fun k q ↦ 1 + A.eps (A.base k) ^ 2 * b k q :=
    (Good.const A 1).add ((Good.eps_pow A 2).mul P.rise_good)
  have h₁ := P.height.reads.word P.height.smooth P.height.periodic hgood P.height.isOpen P.height.subset
    P.height.radius w k hk z hz hz₁
  rw [← h₁, transitionHeight_eq hε, seedInner_word_clock hε]
  beta_reduce
  rw [seedInnerClock_apply]
  rfl

private theorem chart_mem {k : K} (hk : A.base k = i) {z : Phys} (hz : z ∈ A.seedInnerDom k I) :
    A.seedInnerChart k z ∈ A.dom k := by
  refine seedInnerChart_mem (fun r hr ↦ ?_) hz
  rw [A.lo_eq, hk]
  exact ⟨by linarith only [(P.height.subset hr).1], by linarith only [(P.height.subset hr).2]⟩

/-- The families of the letters of the height. -/
private theorem letter_eq (l : MixedLetter) (k : K) :
    EqOn (A.seedInnerLetter l (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * b k q) k)
      (fun q ↦ A.eps (A.base k) ^ 2 * A.seedInnerLetter l b k q) (A.dom k) := fun q hq ↦ by
  have h₁ (d : Lift) : fderiv ℝ (fun q ↦ 1 + A.eps (A.base k) ^ 2 * b k q) q d =
      A.eps (A.base k) ^ 2 * fderiv ℝ (b k) q d :=
    DFunLike.congr_fun (((P.rise_good.reg.differentiableAt hq).hasFDerivAt.const_mul
      (A.eps (A.base k) ^ 2)).const_add 1).fderiv d
  rcases l with _ | j | j
  · exact h₁ _
  · change 2 * Real.pi * fderiv ℝ (fun q ↦ 1 + A.eps (A.base k) ^ 2 * b k q) q _ =
      A.eps (A.base k) ^ 2 * (2 * Real.pi * _)
    rw [h₁, mul_left_comm]
    rfl
  · exact h₁ _

private theorem word_none (k : K) : EqOn (A.seedInnerWord (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * b k q) [none] k)
    (fun q ↦ -(A.eps (A.base k) ^ 2) * (1 + A.eps (A.base k) * s k q)) (A.dom k) := fun q hq ↦ by
  refine (P.letter_eq none k hq).trans ?_
  change A.eps (A.base k) ^ 2 * seedTaperDir ((1, 0), 0) b k q = _
  rw [P.speed_eq k q hq]
  ring

private theorem word_some_none (l : ShiftedAcousticTangentialLetter) (k : K) :
    EqOn (A.seedInnerWord (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * b k q) [some l, none] k)
      (fun q ↦ -(A.eps (A.base k) ^ 3) * A.seedInnerLetter (some l) s k q) (A.dom k) := fun q hq ↦ by
  have h₁ := seedInnerLetter_congr (A := A) (F := fun k q ↦ -(A.eps (A.base k) ^ 2) * (1 + A.eps (A.base k) * s k q))
    (fun k ↦ P.word_none k) (some l) k hq
  refine h₁.trans ?_
  have h₂ (d : Lift) : fderiv ℝ (fun q ↦ -(A.eps (A.base k) ^ 2) * (1 + A.eps (A.base k) * s k q)) q d =
      -(A.eps (A.base k) ^ 3) * fderiv ℝ (s k) q d := by
    have h₃ := DFunLike.congr_fun ((((P.speed_good.reg.differentiableAt hq).hasFDerivAt.const_mul
      (A.eps (A.base k))).const_add 1).const_mul (-(A.eps (A.base k) ^ 2))).fderiv d
    refine h₃.trans ?_
    change -(A.eps (A.base k) ^ 2) * (A.eps (A.base k) * fderiv ℝ (s k) q d) = _
    ring
  rcases l with j | j
  · change 2 * Real.pi * fderiv ℝ (fun q ↦ -(A.eps (A.base k) ^ 2) * (1 + A.eps (A.base k) * s k q)) q _ =
      -(A.eps (A.base k) ^ 3) * (2 * Real.pi * _)
    rw [h₂, mul_left_comm]
    rfl
  · exact h₂ _

private theorem word_rot_rot (j : Fin 3) (k : K) :
    EqOn (A.seedInnerWord (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * b k q) [some (.inr j), some (.inr j)] k)
      (fun q ↦ A.eps (A.base k) ^ 2 * A.rot (j, j + 1) (A.rot (j, j + 1) b) k q) (A.dom k) := fun q hq ↦ by
  have h₁ := seedInnerLetter_congr (A := A) (F := fun k q ↦ A.eps (A.base k) ^ 2 * A.seedInnerLetter (some (.inr j)) b k q)
    (fun k ↦ P.letter_eq (some (.inr j)) k) (some (.inr j)) k hq
  exact h₁.trans (seedInnerLetter_const_mul (P.rise_good.seedInner_letter (some (.inr j))).reg
    (fun i ↦ A.eps i ^ 2) (some (.inr j)) k hq)

/-- The derivative along the clock. -/
private theorem clock_letters (F : K → Lift → ℝ) (k : K) (q : Lift) :
    Ω.1 * A.seedInnerLetter (some (.inl 0)) F k q + Ω.2 * A.seedInnerLetter (some (.inl 1)) F k q =
      seedTaperDir (seedTaperTimeDir A.time) F k q := by
  have h₁ : seedTaperTimeDir A.time = (2 * Real.pi * Ω.1) • ((0, (1, 0)) : Lift) + (2 * Real.pi * Ω.2) • ((0, (0, 1)) : Lift) := by
    have h₂ : seedTaperTimeDir A.time = (0, (2 * Real.pi) • Ω) := by
      rw [P.clock]
      rfl
    rw [h₂]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : ℝ × (ℝ × ℝ)) = _ • 0 + _ • 0
      rw [smul_zero, smul_zero, add_zero]
    · change 2 * Real.pi * Ω.1 = 2 * Real.pi * Ω.1 * 1 + 2 * Real.pi * Ω.2 * 0
      ring
    · change 2 * Real.pi * Ω.2 = 2 * Real.pi * Ω.1 * 0 + 2 * Real.pi * Ω.2 * 1
      ring
  change _ = fderiv ℝ (F k) q (seedTaperTimeDir A.time)
  rw [h₁, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change Ω.1 * (2 * Real.pi * fderiv ℝ (F k) q (0, (1, 0))) + Ω.2 * (2 * Real.pi * fderiv ℝ (F k) q (0, (0, 1))) = _
  ring

/-- Section 4.2 and Section 6.3, for the proof of (6.9): the scalar functions at a point over the
sphere are the values of the families, where the velocity is not zero.
-/
theorem scalars {k : K} (hk : A.base k = i) {z : Phys} (hz : z ∈ A.seedInnerDom k I) (hz₁ : ‖z.2.2‖ = 1) :
    let ε := A.eps i
    let q := A.seedInnerChart k z
    let x : Phys := (ε ^ 2 * z.1, z.2)
    (-dampingAmbientWord J h [none] x = 1 + ε * s k q) ∧ outerChartRefVelocity J h G x = R k q ∧
      (∀ j, dampingAmbientWord J h [some (.inr j)] x = ε ^ 2 * A.rot (j, j + 1) b k q) ∧
      (ε ^ 2)⁻¹ * outerChartRefTimeFun ε J Ω h (outerChartRefVelocity J h G) x =
        SeedTaperGraph.seedInnerDensity A R b k q ∧
      outerChartRefReactionFun ε J h (outerChartRefVelocity J h G) (outerChartRefVelocity' J h G) x =
        A.seedInnerReaction b s R R₁ k q ∧
      -(outerChartRefClock J Ω (dampingAmbientWord J h [none]) x) / (2 * ε) =
        1 / 2 * seedTaperDir (seedTaperTimeDir A.time) s k q ∧
      (∀ j : Fin 3, -(dampingAmbientWord J h [some (.inr j), none] x) / (2 * ε) = 1 / 2 * A.rot (j, j + 1) s k q) ∧
      outerExactModel (ε * J) L (ε⁻¹ • Ω) G (h x, x.2) = X k q := by
  intro ε q x
  subst hk
  have hε : ε ≠ 0 := (A.eps_pos (A.base k)).ne'
  have hq : q ∈ A.dom k := P.chart_mem rfl hz
  have hw := P.height_word rfl hz hz₁
  -- The words of the height.
  have w₀ : dampingAmbientWord J h [] x = 1 + ε ^ 2 * b k q := by
    have := hw []
    change 1 * _ = _ at this
    rw [one_mul] at this
    exact this
  have w₁ : dampingAmbientWord J h [none] x = -(1 + ε * s k q) := by
    have h₁ := (hw [none]).trans (P.word_none k hq)
    change ε ^ 2 * 1 * dampingAmbientWord J h [none] x = -(ε ^ 2) * (1 + ε * s k q) at h₁
    have h₂ : ε ^ 2 * dampingAmbientWord J h [none] x = ε ^ 2 * -(1 + ε * s k q) := by linear_combination h₁
    exact mul_left_cancel₀ (pow_ne_zero 2 hε) h₂
  have w₂ (l : ShiftedAcousticTangentialLetter) : dampingAmbientWord J h [some l] x =
      ε ^ 2 * A.seedInnerLetter (some l) b k q := by
    have h₁ := (hw [some l]).trans (P.letter_eq (some l) k hq)
    change 1 * 1 * dampingAmbientWord J h [some l] x = _ at h₁
    rw [one_mul, one_mul] at h₁
    exact h₁
  have w₃ (l : ShiftedAcousticTangentialLetter) : dampingAmbientWord J h [some l, none] x =
      -ε * A.seedInnerLetter (some l) s k q := by
    have h₁ := (hw [some l, none]).trans (P.word_some_none l k hq)
    change 1 * (ε ^ 2 * 1) * dampingAmbientWord J h [some l, none] x = -(ε ^ 3) * _ at h₁
    have h₂ : ε ^ 2 * dampingAmbientWord J h [some l, none] x = ε ^ 2 * (-ε * A.seedInnerLetter (some l) s k q) := by
      linear_combination h₁
    exact mul_left_cancel₀ (pow_ne_zero 2 hε) h₂
  have w₄ (j : Fin 3) : dampingAmbientWord J h [some (.inr j), some (.inr j)] x =
      ε ^ 2 * A.rot (j, j + 1) (A.rot (j, j + 1) b) k q := by
    have h₁ := (hw [some (.inr j), some (.inr j)]).trans (P.word_rot_rot j k hq)
    change 1 * (1 * 1) * dampingAmbientWord J h [some (.inr j), some (.inr j)] x = _ at h₁
    rw [one_mul, one_mul, one_mul] at h₁
    exact h₁
  have hR : outerChartRefVelocity J h G x = R k q := P.velocity k rfl z hz hz₁
  have hR₁ : outerChartRefVelocity' J h G x = R₁ k q := P.slope k rfl z hz hz₁
  refine ⟨by rw [w₁, neg_neg], hR, fun j ↦ w₂ (.inr j), ?_, ?_, ?_, fun j ↦ ?_, P.residual k rfl z hz hz₁⟩
  · have hc : outerChartRefClock J Ω h x = ε ^ 2 * seedTaperDir (seedTaperTimeDir A.time) b k q := by
      rw [outerChartRefClock, w₂, w₂, ← P.clock_letters b k q]
      ring
    have hs : ∑ j : Fin 3, dampingAmbientWord J h [some (.inr j)] x ^ 2 =
        ε ^ 4 * (1 / 2 * ∑ a : Plane, A.rot a b k q ^ 2) := by
      rw [A.seedInner_sum_rot_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [w₂]
      change (ε ^ 2 * A.rot (j, j + 1) b k q) ^ 2 = _
      ring
    have w₀' : h x = 1 + ε ^ 2 * b k q := w₀
    rw [outerChartRefTimeFun, hR, hc, hs, w₀']
    change _ = (ε ^ 2)⁻¹ * ((R k q)⁻¹ - (1 + ε ^ 2 * b k q) + ε * seedTaperDir (seedTaperTimeDir A.time) b k q -
      ε ^ 2 / 4 * (1 / 2 * ∑ a : Plane, A.rot a b k q ^ 2))
    field_simp
  · have hs : ∑ j : Fin 3, dampingAmbientWord J h [some (.inr j), some (.inr j)] x =
        ε ^ 2 * ∑ j : Fin 3, A.rot (j, j + 1) (A.rot (j, j + 1) b) k q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ w₄ j
    rw [outerChartRefReactionFun, hR, hR₁, w₁, hs]
    change _ = (1 + ε * s k q) * (R₁ k q * (R k q)⁻¹ ^ 2 - 1 / 4 * ∑ j : Fin 3, A.rot (j, j + 1) (A.rot (j, j + 1) b) k q)
    field_simp
  · have hc : outerChartRefClock J Ω (dampingAmbientWord J h [none]) x =
        -ε * seedTaperDir (seedTaperTimeDir A.time) s k q := by
      change Ω.1 * dampingAmbientWord J h [some (.inl 0), none] x + Ω.2 * dampingAmbientWord J h [some (.inl 1), none] x = _
      rw [w₃, w₃, ← P.clock_letters s k q]
      ring
    rw [hc]
    field_simp
  · rw [w₃]
    change -(-ε * A.rot (j, j + 1) s k q) / (2 * ε) = _
    field_simp

end SeedInnerProfile

end SeedTaperAtlas

end NLW
